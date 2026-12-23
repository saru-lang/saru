// Package core is the language both source languages lower to. The verifier,
// the interpreter and the backend read nothing else.
package core

import (
	"fmt"
	"math/big"
)

type Pos struct {
	File string `json:"file"`
	Line int    `json:"line"`
	Col  int    `json:"column"`
}

func (p Pos) String() string { return fmt.Sprintf("%s:%d:%d", p.File, p.Line, p.Col) }

type Type uint8

const (
	None Type = iota
	Int
	Bool
	List
)

func (t Type) String() string { return [...]string{"nothing", "int", "bool", "list[int]"}[t] }

type Kind uint8

const (
	Num Kind = iota
	Truth
	Var
	Old
	Neg
	Not
	Add
	Sub
	Mul
	Div
	Mod
	Eq
	Ne
	Lt
	Le
	And
	Or
	Cond
	Call
	Index
	Len
	Set
	All
	Any
)

// Expr is a pure expression. All and Any bind Name; their Args are
// [body], [list, body] or [low, high, body].
type Expr struct {
	Kind Kind
	Pos  Pos
	Type Type
	Name string
	Num  *big.Int
	Args []*Expr
}

type Param struct {
	Name string
	Type Type
	Mut  bool
}

// Def is a total function of the specification language.
type Def struct {
	Pos       Pos
	Name      string
	Params    []Param
	Result    Type
	Decreases *Expr
	Body      *Expr
}

// Spec states what an implementation must do, either by computing the answer
// (Returns) or by checking one (Checks).
type Spec struct {
	Pos      Pos
	Name     string
	Params   []Param
	Result   Param
	Requires []*Expr
	Returns  *Expr
	Checks   []*Expr
}

type StmtKind uint8

const (
	Let StmtKind = iota
	Assign
	Store
	If
	While
	CallStmt
	Assert
	Return
)

type Stmt struct {
	Kind       StmtKind
	Pos        Pos
	Name       string
	Ghost      bool
	Declares   bool
	Mut        bool
	Type       Type
	Index      *Expr
	Expr       *Expr
	Then       []*Stmt
	Else       []*Stmt
	Invariants []*Expr
	Decreases  *Expr
	Callee     string
	Args       []*Expr
}

type Fn struct {
	Pos        Pos
	Name       string
	Proof      bool
	Params     []Param
	Result     Type
	Implements *Spec
	Requires   []*Expr
	Ensures    []*Expr
	Decreases  *Expr
	Body       []*Stmt
}

// Output is the parameter whose final value is the function's result, when it
// returns none.
func (f *Fn) Output() string {
	for _, p := range f.Params {
		if p.Mut {
			return p.Name
		}
	}
	return ""
}

type Program struct {
	Defs  []*Def
	Specs []*Spec
	Fns   []*Fn
}

func (p *Program) Def(name string) *Def {
	for _, d := range p.Defs {
		if d.Name == name {
			return d
		}
	}
	return nil
}

func (p *Program) Fn(name string) *Fn {
	for _, f := range p.Fns {
		if f.Name == name {
			return f
		}
	}
	return nil
}

func (p *Program) Spec(name string) *Spec {
	for _, s := range p.Specs {
		if s.Name == name {
			return s
		}
	}
	return nil
}

type Diagnostic struct {
	Pos            Pos      `json:"position"`
	Code           string   `json:"code"`
	Message        string   `json:"message"`
	Function       string   `json:"function,omitempty"`
	Goal           string   `json:"goal,omitempty"`
	Facts          []string `json:"facts,omitempty"`
	Counterexample string   `json:"counterexample,omitempty"`
}

func (d *Diagnostic) Error() string { return fmt.Sprintf("%s: %s: %s", d.Pos, d.Code, d.Message) }

func Fail(pos Pos, code, format string, args ...any) {
	panic(&Diagnostic{Pos: pos, Code: code, Message: fmt.Sprintf(format, args...)})
}

func Catch(d **Diagnostic) {
	if r := recover(); r != nil {
		var ok bool
		if *d, ok = r.(*Diagnostic); !ok {
			panic(r)
		}
	}
}
