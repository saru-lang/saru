package verify

import (
	"bufio"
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
	// tries learns what is used here, or if this is apart decides what may be.
	tries *Tries
	apart bool

	lock sync.Mutex
	// wanted has the claims at hand by function, or is nil for whatever there is.
	wanted  map[string]map[print]bool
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

func openLibrary(opt Options, now time.Time) *library {
	return &library{dir: opt.Proofs, std: opt.Std, tries: opt.Tries, apart: opt.Apart, today: day(now), shelves: map[string]*shelf{}, saved: now}
}

// want tells the library which proofs it will be asked for, besides those that
// it knows of.
func (l *library) want(claims []*claim) {
	l.lock.Lock()
	defer l.lock.Unlock()
	if l.wanted == nil {
		l.wanted = map[string]map[print]bool{}
	}
	again := map[string]bool{}
	for _, c := range claims {
		of := map[print]bool{c.name: true, withHelp(c.name): true}
		if c.known != nil {
			of[c.known.name], of[withHelp(c.known.name)] = true, true
		}
		if !again[c.Fn] {
			// Whoever reads a shelf may be at it with those that were there before.
			maps.Copy(of, l.wanted[c.Fn])
			l.wanted[c.Fn], again[c.Fn] = of, true
		} else {
			maps.Copy(l.wanted[c.Fn], of)
		}
	}
	// What was read before may lack some of them.
	for name := range again {
		s := l.shelves[name]
		if s == nil {
			continue
		}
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
	return filepath.Join(part, name[:2], name+".proofs") // without the end, versions until 0.5 keep theirs
}

const headSize = sha256.Size + 4 + 4 // the print, the day and the length of the proof

// mostPacked is how many bytes at most one byte of a packed file stands for.
const mostPacked = 1032

// readShelf gives the proofs in a file. With wanted, it gives those alone: a file
// also has the proofs of earlier versions of a function and of others with its
// name, which may be a hundred times as many. So the file begins with the number of its
// proofs and the heads of all, in their order, and only behind that come the proofs, packed
// together. Most often a check that finds nothing reads the heads alone.
func readShelf(file string, wanted map[print]bool) map[print]*kept {
	out := map[print]*kept{}
	in, err := os.Open(file)
	if err != nil {
		return out
	}
	defer in.Close()
	is, err := in.Stat()
	if err != nil {
		return out
	}
	var count [4]byte
	if _, err := io.ReadFull(in, count[:]); err != nil {
		return out
	}
	n := int64(binary.LittleEndian.Uint32(count[:])) * headSize
	size := is.Size() - n - int64(len(count))
	if size < 0 {
		return out // the file is damaged
	}
	heads := make([]byte, n)
	if _, err := io.ReadFull(in, heads); err != nil {
		return out
	}
	last := -1
	for i := range len(heads) / headSize {
		if wanted == nil || wanted[print(heads[i*headSize:])] {
			last = i
		}
	}
	if last < 0 {
		return out
	}
	from := flate.NewReader(bufio.NewReader(in))
	for i := range last + 1 {
		head := heads[i*headSize:][:headSize]
		n := int64(binary.LittleEndian.Uint32(head[sha256.Size+4:]))
		if n > mostPacked*size {
			return out // the file is damaged
		}
		if wanted != nil && !wanted[print(head)] {
			if _, err := io.CopyN(io.Discard, from, n); err != nil {
				return out
			}
			continue
		}
		proof := make([]byte, n)
		if _, err := io.ReadFull(from, proof); err != nil {
			return out
		}
		out[print(head)] = &kept{binary.LittleEndian.Uint32(head[sha256.Size:]), proof}
	}
	return out
}

// open reads the file when the shelf is first asked. The caller has the lock.
func (s *shelf) open() {
	if s.proofs == nil {
		s.proofs = readShelf(s.file, s.wanted)
	}
}

// find gives what is kept for a claim. The day of its last use is written down once
// a week, since a file that is written costs more than one that is read.
func (l *library) find(o *Obligation, p print) []byte {
	at := ofClaim{o.Fn, p}
	if l.apart {
		if proof, ask := l.tries.find(at); proof != nil || !ask {
			return proof
		}
	}
	s := l.shelf(o)
	s.lock.Lock()
	defer s.lock.Unlock()
	s.open()
	k := s.proofs[p]
	if k == nil {
		return nil
	}
	l.tries.uses(at)
	if k.used+usedEvery <= l.today {
		k.used, s.stale = l.today, true
	}
	return k.proof
}

const usedEvery = 7 // days

// load gives a proof, and what the search for it took.
func (l *library) load(o *Obligation, p print) (proof *kernel.Step, spent int) {
	kept := l.find(o, p)
	if len(kept) < 4 {
		return nil, 0
	}
	step, err := unpack(kept[4:])
	if err != nil {
		return nil, 0
	}
	return step, int(binary.LittleEndian.Uint32(kept))
}

func (l *library) store(o *Obligation, p print, step *kernel.Step, spent int) error {
	proof, err := pack(step)
	if err != nil {
		return err
	}
	return l.keep(o, p, append(binary.LittleEndian.AppendUint32(nil, uint32(spent)), proof...))
}

// notesHead begins the note that stands in the place of a proof if a claim needs
// the ranges of the loops of its function. No search takes as many steps as it
// would say.
const notesHead = "ranges "

// note says with which ranges of loops a claim was proved, what the search for these
// took, and what was spent on the claim before.
type note struct {
	Ranges        [][]guess
	Search, Spent int
	Following     bool `json:",omitempty"`
	// Brief says that only the places of some claims were asked, see job.undecided.
	Brief bool `json:",omitempty"`
}

func (n *note) kind() widening {
	switch {
	case n.Brief:
		return byNoteOfBrief
	case n.Following:
		return byNoteOfFollowing
	}
	return byNote
}

func (l *library) storeNote(c *claim, n *note) error {
	text, err := json.Marshal(n)
	if err != nil {
		return err
	}
	return l.keep(c.Obligation, c.name, append([]byte(notesHead), text...))
}

func (l *library) loadNote(c *claim) *note {
	text, ok := bytes.CutPrefix(l.find(c.Obligation, c.name), []byte(notesHead))
	n := &note{}
	if !ok || json.Unmarshal(text, n) != nil || n.Spent < 0 || n.Search < 0 {
		return nil
	}
	return n
}

func (l *library) keep(o *Obligation, p print, proof []byte) error {
	at := ofClaim{o.Fn, p}
	if l.apart {
		l.tries.keep(at, proof)
		return nil
	}
	l.tries.uses(at)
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
	l.release(o)
	return nil
}

// release forgets a shelf that was only read.
func (l *library) release(o *Obligation) {
	s := l.shelf(o)
	s.lock.Lock()
	defer s.lock.Unlock()
	if !s.stale {
		s.proofs = nil
	}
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
	prints := slices.DeleteFunc(slices.SortedFunc(maps.Keys(all), func(a, b print) int { return bytes.Compare(a[:], b[:]) }), func(p print) bool {
		return all[p].used+uint32(cache.Unused/(24*time.Hour)) < today
	})
	var b bytes.Buffer
	b.Write(binary.LittleEndian.AppendUint32(nil, uint32(len(prints))))
	for _, p := range prints {
		head := binary.LittleEndian.AppendUint32(p[:], all[p].used)
		b.Write(binary.LittleEndian.AppendUint32(head, uint32(len(all[p].proof))))
	}
	w := packers.Get().(*flate.Writer)
	defer packers.Put(w)
	w.Reset(&b)
	for _, p := range prints {
		w.Write(all[p].proof)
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

// printer tells one claim from another by all that its proof can rest on, and by the
// search for it. The claims of a function share most of it.
type printer struct {
	search string   // the name of the search that looks for the proofs
	facts  sync.Map // of *kernel.Term to *said
	defs   sync.Map // of *kernel.Def to *said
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

func (p *printer) of(o *Obligation, sq kernel.Sequent) print {
	h := sha256.New()
	// What another search found may have taken it more steps or fewer than this one takes,
	// and what is kept must not decide if a function keeps to its limit.
	fmt.Fprintln(h, "with steps", p.search)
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
	for _, f := range sq.Assumptions() {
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
