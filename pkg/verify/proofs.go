package verify

import (
	"bytes"
	"compress/flate"
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"syscall"
	"time"

	"github.com/saru-lang/saru/pkg/cache"
	"github.com/saru-lang/saru/pkg/kernel"
)

type print = [sha256.Size]byte

// flushEvery bounds the work that is lost when a check is stopped.
const flushEvery = 5 * time.Second

// library keeps proofs in a directory that all packages and worktrees of a
// person share. What it returns is not trusted, so a damaged file costs no more
// than the time to prove its claims again.
type library struct {
	dir   string
	std   bool // whether files without a prefix are of the standard library
	today uint32

	// wanted has the claims at hand by function, or is nil for whatever there is.
	wanted map[string]map[print]bool

	lock    sync.Mutex
	shelves map[string]*shelf

	saving sync.Mutex
	saved  time.Time
}

// shelf keeps the proofs of one function in one file, whatever package or
// version of it they are for. Most are far smaller than a block of the disk and
// much alike, so a file for each would take many times the room.
type shelf struct {
	file   string
	wanted map[print]bool
	lock   sync.Mutex
	proofs map[print]*kept
	stale  bool // the file lacks a proof or the day of its last use
}

// kept is an encoded proof and the day of its last use.
type kept struct {
	used  uint32
	proof []byte
}

func openLibrary(dir string, std bool, now time.Time) *library {
	return &library{dir: dir, std: std, today: day(now), shelves: map[string]*shelf{}, saved: now}
}

// want tells the library which proofs it will be asked for, besides those that
// it knows of.
func (l *library) want(todo []*Obligation, prints []print) {
	if l.wanted == nil {
		l.wanted = map[string]map[print]bool{}
	}
	for i, o := range todo {
		if l.wanted[o.Fn] == nil {
			l.wanted[o.Fn] = map[print]bool{}
		}
		l.wanted[o.Fn][prints[i]], l.wanted[o.Fn][withHelp(prints[i])] = true, true
	}
	// What was read before may lack some of them.
	for name, s := range l.shelves {
		if s.lock.Lock(); s.proofs != nil {
			now := readShelf(s.file, l.wanted[name])
			maps.Copy(now, s.proofs)
			s.proofs = now
		}
		s.wanted = l.wanted[name]
		s.lock.Unlock()
	}
}

func day(at time.Time) uint32 { return uint32(at.Unix() / (24 * 60 * 60)) }

func (l *library) shelf(o *Obligation) *shelf {
	l.lock.Lock()
	s := l.shelves[o.Fn]
	if s == nil {
		s = &shelf{file: filepath.Join(l.dir, l.shelfOf(o)), wanted: l.wanted[o.Fn]}
		l.shelves[o.Fn] = s
	}
	l.lock.Unlock()
	return s
}

// shelfOf names the file for the proofs of a function. Those of the standard
// library stand apart, so that tests can use them and no others.
func (l *library) shelfOf(o *Obligation) string {
	part := "own"
	if l.std || strings.HasPrefix(o.Pos.File, "std/") {
		part = "std"
	}
	name := fmt.Sprintf("%x", sha256.Sum256([]byte(o.Fn)))
	return filepath.Join(part, name[:2], name)
}

const headSize = sha256.Size + 4 + 4 // the print, the day and the length of the proof

// mostPacked is how many bytes at most one byte of a packed file stands for.
const mostPacked = 1032

// readShelf gives the proofs in a file. With wanted, it gives those alone: a file
// also has the proofs of earlier versions of a function and of others with its
// name, which may be a hundred times as many.
func readShelf(file string, wanted map[print]bool) map[print]*kept {
	out := map[print]*kept{}
	packed, err := os.ReadFile(file)
	if err != nil {
		return out
	}
	from := flate.NewReader(bytes.NewReader(packed))
	for {
		var head [headSize]byte
		if _, err := io.ReadFull(from, head[:]); err != nil {
			return out
		}
		n := int(binary.LittleEndian.Uint32(head[sha256.Size+4:]))
		if n > mostPacked*len(packed) {
			return out // the file is damaged
		}
		if wanted != nil && !wanted[print(head[:])] {
			if _, err := io.CopyN(io.Discard, from, int64(n)); err != nil {
				return out
			}
			continue
		}
		proof := make([]byte, n)
		if _, err := io.ReadFull(from, proof); err != nil {
			return out
		}
		out[print(head[:])] = &kept{binary.LittleEndian.Uint32(head[sha256.Size:]), proof}
	}
}

// open reads the file when the shelf is first asked. The caller has the lock.
func (s *shelf) open() {
	if s.proofs == nil {
		s.proofs = readShelf(s.file, s.wanted)
	}
}

func (l *library) load(o *Obligation, p print) *kernel.Step {
	s := l.shelf(o)
	s.lock.Lock()
	s.open()
	k := s.proofs[p]
	if k != nil && k.used != l.today {
		k.used, s.stale = l.today, true
	}
	s.lock.Unlock()
	if k == nil {
		return nil
	}
	step, err := unpack(k.proof)
	if err != nil {
		return nil
	}
	return step
}

func (l *library) store(o *Obligation, p print, step *kernel.Step) error {
	proof, err := pack(step)
	if err != nil {
		return err
	}
	return l.keep(o, p, proof)
}

// rangesHead begins the note that stands in the place of a proof if a claim
// needs the ranges of the loops of its function. No packed proof begins so.
const rangesHead = "ranges "

func (l *library) storeRanges(o *Obligation, p print, ranges [][]guess) error {
	note, err := json.Marshal(ranges)
	if err != nil {
		return err
	}
	return l.keep(o, p, append([]byte(rangesHead), note...))
}

func (l *library) loadRanges(o *Obligation, p print) (ranges [][]guess) {
	s := l.shelf(o)
	s.lock.Lock()
	defer s.lock.Unlock()
	s.open()
	k := s.proofs[p]
	if k == nil {
		return nil
	}
	note, ok := bytes.CutPrefix(k.proof, []byte(rangesHead))
	if !ok || json.Unmarshal(note, &ranges) != nil {
		return nil
	}
	if k.used != l.today {
		k.used, s.stale = l.today, true
	}
	return ranges
}

func (l *library) keep(o *Obligation, p print, proof []byte) error {
	s := l.shelf(o)
	s.lock.Lock()
	s.open()
	s.proofs[p], s.stale = &kept{l.today, bytes.Clone(proof)}, true
	s.lock.Unlock()
	if !l.saving.TryLock() {
		return nil
	}
	defer l.saving.Unlock()
	if time.Since(l.saved) < flushEvery {
		return nil
	}
	return l.save()
}

// close writes the shelf of a function whose claims are all dealt with, and
// forgets it. The shelves of a large module take gigabytes together. One that is
// asked again is read again.
func (l *library) close(o *Obligation) error {
	s := l.shelf(o)
	if err := s.save(l.today); err != nil {
		return err
	}
	s.lock.Lock()
	defer s.lock.Unlock()
	if !s.stale {
		s.proofs = nil
	}
	return nil
}

func (l *library) save() error {
	l.lock.Lock()
	shelves := slices.Collect(maps.Values(l.shelves))
	l.lock.Unlock()
	for _, s := range shelves {
		if err := s.save(l.today); err != nil {
			return err
		}
	}
	l.saved = time.Now()
	return nil
}

// packers are used again, because each takes more memory than most shelves.
var packers = sync.Pool{New: func() any {
	w, err := flate.NewWriter(nil, flate.BestSpeed)
	if err != nil {
		panic(err) // only another level than this one could fail
	}
	return w
}}

// save adds to the file what it lacks and leaves out what nobody has used for
// long. Other checks may read and write the same file: a reader sees it as it
// was before or after, and writers take turns.
func (s *shelf) save(today uint32) error {
	s.lock.Lock()
	defer s.lock.Unlock()
	if !s.stale {
		return nil
	}
	dir := filepath.Dir(s.file)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	turn, err := os.Open(dir)
	if err != nil {
		return err
	}
	defer turn.Close()
	if err := syscall.Flock(int(turn.Fd()), syscall.LOCK_EX); err != nil {
		return err
	}
	all := readShelf(s.file, nil)
	for p, k := range s.proofs {
		if old := all[p]; old == nil || old.used <= k.used {
			all[p] = k
		}
	}
	var b bytes.Buffer
	w := packers.Get().(*flate.Writer)
	defer packers.Put(w)
	w.Reset(&b)
	for _, p := range slices.SortedFunc(maps.Keys(all), func(a, b print) int { return bytes.Compare(a[:], b[:]) }) {
		k := all[p]
		if k.used+uint32(cache.Unused/(24*time.Hour)) < today {
			continue
		}
		head := binary.LittleEndian.AppendUint32(p[:], k.used)
		w.Write(binary.LittleEndian.AppendUint32(head, uint32(len(k.proof))))
		w.Write(k.proof)
	}
	if err := w.Close(); err != nil {
		return err
	}
	part, err := os.CreateTemp(dir, "part")
	if err != nil {
		return err
	}
	_, err = part.Write(b.Bytes())
	if err := errors.Join(err, part.Close()); err != nil {
		return errors.Join(err, os.Remove(part.Name()))
	}
	s.stale = false
	return os.Rename(part.Name(), s.file)
}

// printer tells one claim from another by all that its proof can rest on. The
// claims of a function share most of it.
type printer struct {
	facts sync.Map // of *kernel.Term to *said
	defs  sync.Map // of *kernel.Def to *said
}

// said is the print of something and the defs it speaks of.
type said struct {
	print print
	names []string
}

func names(of ...*kernel.Term) []string {
	var out []string
	seen := map[*kernel.Term]bool{}
	var reach func(t *kernel.Term)
	reach = func(t *kernel.Term) {
		if t == nil || seen[t] {
			return
		}
		seen[t] = true
		if t.Op == kernel.OpApp && !slices.Contains(out, t.Name) {
			out = append(out, t.Name)
		}
		for _, a := range t.Args {
			reach(a)
		}
	}
	for _, t := range of {
		reach(t)
	}
	return out
}

func (p *printer) fact(t *kernel.Term) *said {
	if old, ok := p.facts.Load(t); ok {
		return old.(*said)
	}
	s := &said{t.Print(), names(t)}
	p.facts.Store(t, s)
	return s
}

func (p *printer) def(d *kernel.Def) *said {
	if old, ok := p.defs.Load(d); ok {
		return old.(*said)
	}
	h := sha256.New()
	of := []*kernel.Term{d.Body, d.Promise}
	write := func(params []*kernel.Term, of ...*kernel.Term) {
		fmt.Fprintln(h, len(params))
		for _, t := range slices.Concat(params, of) {
			var at print
			if t != nil {
				at = t.Print()
			}
			h.Write(at[:])
		}
	}
	write(d.Params, of...)
	fmt.Fprintln(h, d.Out)
	for _, l := range d.Lemmas {
		write(l.Params, l.Claim)
		of = append(of, l.Claim)
	}
	s := &said{print(h.Sum(nil)), names(of...)}
	p.defs.Store(d, s)
	return s
}

func (p *printer) of(o *Obligation) print {
	h := sha256.New()
	reached := map[string]bool{}
	var reach func(names []string)
	reach = func(names []string) {
		for _, n := range names {
			if d := o.Env.Defs[n]; d != nil && !reached[n] {
				reached[n] = true
				reach(p.def(d).names)
			}
		}
	}
	for _, f := range o.Sequent.Assumptions() {
		s := p.fact(f)
		h.Write(s.print[:])
		reach(s.names)
	}
	for _, n := range sortedNames(reached) {
		fmt.Fprintln(h, n)
		d := p.def(o.Env.Defs[n]).print
		h.Write(d[:])
	}
	return print(h.Sum(nil))
}
