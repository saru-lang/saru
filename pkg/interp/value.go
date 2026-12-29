package interp

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Value is a number, a truth value, a list or a value of a declared type.
// Parts holds a list's elements or a constructor's fields.
type Value struct {
	Kind    core.TypeKind
	I       *big.Int
	B       bool
	F       float64
	Name    string
	Variant int
	Parts   []*Value
	Hidden  bool // of a field that only proofs know, whose value nobody has
}

func IntValue(n int64) *Value { return &Value{Kind: core.Int, I: big.NewInt(n)} }

func BoolValue(b bool) *Value { return &Value{Kind: core.Bool, B: b} }

func ListValue(ns ...int64) *Value {
	v := &Value{Kind: core.List}
	for _, n := range ns {
		v.Parts = append(v.Parts, IntValue(n))
	}
	return v
}

func TextValue(s string) *Value {
	v := &Value{Kind: core.List}
	for i := 0; i < len(s); i++ {
		v.Parts = append(v.Parts, IntValue(int64(s[i])))
	}
	return v
}

// Bytes returns a list of bytes as text, when it is one.
func (v *Value) Bytes() (string, bool) {
	if v.Kind != core.List {
		return "", false
	}
	b := make([]byte, len(v.Parts))
	for i, p := range v.Parts {
		if p.Kind != core.Int || !p.I.IsInt64() || p.I.Int64() < 0 || p.I.Int64() > 255 {
			return "", false
		}
		b[i] = byte(p.I.Int64())
	}
	return string(b), true
}

func (v *Value) String() string {
	if v.Hidden {
		return "?"
	}
	switch v.Kind {
	case core.Int:
		return v.I.String()
	case core.Bool:
		if v.B {
			return "True"
		}
		return "False"
	case core.Float:
		return strconv.FormatFloat(v.F, 'g', -1, 64)
	case core.Unit:
		return "nothing"
	}
	parts := make([]string, len(v.Parts))
	for i, p := range v.Parts {
		parts[i] = p.String()
	}
	in := strings.Join(parts, ", ")
	if v.Name == core.StringName && len(v.Parts) == 1 {
		if s, ok := v.Parts[0].Bytes(); ok && printable(s) {
			return fmt.Sprintf("%q", s)
		}
	}
	if v.Kind == core.List {
		if s, ok := v.Bytes(); ok && len(s) > 0 && printable(s) {
			return fmt.Sprintf("%q", s)
		}
		return "[" + in + "]"
	}
	if in == "" || in == core.Void { // Ok alone is how programs write it
		return v.Name
	}
	return core.Written(v.Name) + "(" + in + ")"
}

func printable(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] != '\n' && (s[i] < 32 || s[i] > 126) {
			return false
		}
	}
	return true
}

func (v *Value) equal(w *Value) bool {
	if v.Hidden || w.Hidden {
		panic(unknown{what: "a field that only proofs know is compared"})
	}
	if v.Kind != w.Kind || v.B != w.B || v.Variant != w.Variant || len(v.Parts) != len(w.Parts) {
		return false
	}
	if v.Kind == core.Int {
		return v.I.Cmp(w.I) == 0
	}
	if v.Kind == core.Float {
		return math.Float64bits(v.F) == math.Float64bits(w.F)
	}
	for i := range v.Parts {
		if !v.Parts[i].equal(w.Parts[i]) {
			return false
		}
	}
	return true
}

// copied copies what the program at hand copies. Each element is a step, or a
// list that doubles would fill the memory before the steps run out.
func (m *machine) copied(v *Value) *Value {
	m.tick()
	w := *v
	w.Parts = make([]*Value, len(v.Parts))
	for i, p := range v.Parts {
		w.Parts[i] = m.copied(p)
	}
	return &w
}

func (v *Value) copy() *Value {
	w := *v
	w.Parts = make([]*Value, len(v.Parts))
	for i, p := range v.Parts {
		w.Parts[i] = p.copy()
	}
	return &w
}
