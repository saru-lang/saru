package frontend

import (
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// local is a name in reach of the statement at hand.
type local struct {
	mut bool
	// read says that something looks at its value. One that nothing looks at is
	// refused, for it is often another name misspelled.
	read bool
	pos  core.Pos
}

// unwanted is the name for a value that nothing reads.
const unwanted = "_"

func (p *parser) enter() { p.names = append(p.names, map[string]*local{}) }

func (p *parser) leave() {
	last := len(p.names) - 1
	var unread []string
	for n, l := range p.names[last] {
		if !l.read {
			unread = append(unread, n)
		}
	}
	slices.SortFunc(unread, func(a, b string) int {
		if p.names[last][a].pos.Before(p.names[last][b].pos) {
			return -1
		}
		return 1
	})
	for _, n := range unread {
		if !p.broken {
			p.src.mistake(p.names[last][n].pos, "unread", "nothing reads %s; if its value is not wanted, write %s in the place of the name", n, unwanted)
		}
	}
	p.names = p.names[:last]
}

func (p *parser) know(n token, mut bool) {
	if n.text != unwanted {
		p.names[len(p.names)-1][n.text] = &local{mut: mut, read: n.text == core.EffectsName || n.pos.Made != 0, pos: n.pos}
	}
}

// bound gives what is known of a name that has a value already.
func (p *parser) bound(name string) *local {
	for i := len(p.names) - 1; i >= 0; i-- {
		if l := p.names[i][name]; l != nil {
			return l
		}
	}
	return nil
}

func (p *parser) reads(name string) {
	if l := p.bound(name); l != nil {
		l.read = true
	}
}

// aside gives a name to a value that has none in the text.
func (p *parser) aside() string {
	p.asides++
	return fmt.Sprintf("%s'%d", unwanted, p.asides)
}
