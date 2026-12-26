package interp

import (
	"errors"
	"fmt"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
)

// toFix is how many steps the value of one constant may take, which is about a
// second.
const toFix = 5000000

// Constant works out what a constant is, as code has it.
func Constant(prog *core.Program, f *core.Fn) (*Value, error) {
	once, _ := prog.Fixed.LoadOrStore(f, sync.OnceValues(func() (v *Value, err error) {
		defer guard(&err)
		m := &machine{prog: prog, steps: toFix, fixed: true}
		return m.call(f, nil), nil
	}))
	return once.(func() (*Value, error))()
}

// Unfixed says why a constant has no value.
func Unfixed(f *core.Fn, err error) string {
	why := err.Error()
	if errors.Is(err, errBudget) {
		why = "that takes too many steps"
	} else if errors.Is(err, errPromised) {
		why = "it uses what is known only when the program runs, or what only proofs have"
	}
	return fmt.Sprintf("%s cannot be worked out when the program is built: %s", core.ConstantNamed(core.Plain(f.Name)), why)
}

// constant gives the value of a constant, which is worked out once.
func (m *machine) constant(name string, run func() *Value) *Value {
	v := m.constants[name]
	if v == nil {
		if v = run(); m.constants == nil {
			m.constants = map[string]*Value{}
		}
		m.constants[name] = v
	}
	return v
}
