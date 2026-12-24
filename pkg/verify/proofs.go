package verify

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/gob"
	"errors"
	"fmt"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/saru-lang/saru/pkg/kernel"
)

type print = [sha256.Size]byte

const (
	// fullShelf is the size at which a file forgets proofs that nobody asked for.
	fullShelf = 64 << 20
	// flushEvery bounds the work that is lost when a check is stopped.
	flushEvery = 5 * time.Second
)

// shelf keeps the proofs of one module in one file: each is a fingerprint, a
// length and the encoded proof. What it returns is not trusted, so a damaged
// file costs no more than the time to prove its claims again.
type shelf struct {
	file   string
	lock   sync.Mutex
	proofs map[print][]byte
	asked  map[print]bool
	size   int
	fresh  bool
	saved  time.Time
}

func openShelf(file string) *shelf {
	s := &shelf{file: file, proofs: map[print][]byte{}, asked: map[print]bool{}, saved: time.Now()}
	data, _ := os.ReadFile(file)
	for len(data) > sha256.Size+4 {
		n := int(binary.LittleEndian.Uint32(data[sha256.Size:]))
		if len(data)-sha256.Size-4 < n {
			break
		}
		proof := data[sha256.Size+4:][:n:n]
		s.proofs[print(data)] = proof
		s.size += n
		data = data[sha256.Size+4+n:]
	}
	return s
}

func (s *shelf) load(p print) *kernel.Step {
	s.lock.Lock()
	data := s.proofs[p]
	s.asked[p] = true
	s.lock.Unlock()
	step := &kernel.Step{}
	if data == nil || gob.NewDecoder(bytes.NewReader(data)).Decode(step) != nil {
		return nil
	}
	return step
}

func (s *shelf) store(p print, step *kernel.Step) error {
	var b bytes.Buffer
	if err := gob.NewEncoder(&b).Encode(step); err != nil {
		return err
	}
	s.lock.Lock()
	defer s.lock.Unlock()
	s.size += b.Len() - len(s.proofs[p])
	s.proofs[p], s.fresh = b.Bytes(), true
	if time.Since(s.saved) < flushEvery {
		return nil
	}
	return s.save()
}

// save writes the file anew. Another check may read it at the same time.
func (s *shelf) save() error {
	if !s.fresh {
		return nil
	}
	var b bytes.Buffer
	for p, proof := range s.proofs {
		if s.size > fullShelf && !s.asked[p] {
			continue
		}
		b.Write(p[:])
		b.Write(binary.LittleEndian.AppendUint32(nil, uint32(len(proof))))
		b.Write(proof)
	}
	part, err := os.CreateTemp(filepath.Dir(s.file), "part")
	if err != nil {
		return err
	}
	_, err = part.Write(b.Bytes())
	if err := errors.Join(err, part.Close()); err != nil {
		return errors.Join(err, os.Remove(part.Name()))
	}
	s.fresh, s.saved = false, time.Now()
	return os.Rename(part.Name(), s.file)
}

// shelfOf names the file for the proofs of the claims made in a source file.
func shelfOf(source string) string {
	if strings.HasPrefix(source, "std/") {
		return strings.ReplaceAll(path.Dir(source), "/", ".")
	}
	return "package"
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
