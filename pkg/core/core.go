// Package core is the language both source languages lower to. The verifier,
// the interpreter and the backend read nothing else.
package core

import (
	"fmt"
	"math/big"
	"path"
	"regexp"
	"slices"
	"strings"
	"sync"
)

type Pos struct {
	File string `json:"file"`
	Line int    `json:"line"`
	Col  int    `json:"column"`
	// Made tells the parts of what the compiler made for a place apart. It is
	// negative in code, and positive in promises.
	Made int `json:"-"`
}

func (p Pos) String() string { return fmt.Sprintf("%s:%d:%d", p.File, p.Line, p.Col) }

// Before says that a place of the same file comes first.
func (p Pos) Before(q Pos) bool { return p.Line < q.Line || p.Line == q.Line && p.Col < q.Col }

type TypeKind uint8

const (
	Unit TypeKind = iota
	Int           // unbounded, in specifications and proofs only
	I64
	U8
	U16
	U32
	U64
	Bool
	Float // 64 bits; equal means the same bits
	List  // a mathematical list, in specifications and proofs only
	Slice // elements owned by someone else
	Vec   // elements this value owns
	Named
	Coroutine // a call that may still run; Elem is what it gives
	// The two ends of a channel, whose messages are values of the type Elem.
	Sender
	Receiver
	Atomic // a place that has one Shared of the type Elem after another, which coroutines read and replace
	Lent   // a value of the declared type Elem that someone else owns
)

// Type is a type of either language. A Named type with Args is an instance of
// a generic one; Spec is what specifications call it when that differs.
type Type struct {
	Kind TypeKind
	Name string
	Spec string
	Elem *Type
	Args []*Type
	// Given says that this view stands where the program text has the name of a
	// type parameter.
	Given bool
	// Octet marks the int that promises have for an element of a text. It is an int
	// as any other, but a list of them is bytes and no List[int].
	Octet bool
}

func (t *Type) String() string {
	switch t.Kind {
	case Slice:
		return "view " + (&Type{Kind: Vec, Elem: t.Elem}).String()
	case Lent:
		return "view " + t.Elem.String()
	case Vec:
		if t.Elem.Kind == U8 {
			return "bytes"
		}
		return "vec[" + t.Elem.String() + "]"
	case List:
		if t.Elem.Octet {
			return meantText
		}
		return "list[" + t.Elem.String() + "]"
	case Named:
		return t.Name
	case Coroutine:
		if t.Elem.Kind == Unit {
			return Stored + "Coroutine"
		}
		return Stored + "Coroutine[" + t.Elem.String() + "]"
	case Sender:
		return Stored + "Sender[" + t.Elem.String() + "]"
	case Receiver:
		return Stored + "Receiver[" + t.Elem.String() + "]"
	case Atomic:
		return Stored + "Atomic[" + t.Elem.String() + "]"
	}
	return [...]string{"nothing", "int", "i64", "u8", "u16", "u32", "u64", "bool", "float"}[t.Kind]
}

func (t *Type) IsInt() bool { return t.Kind == Int || t.Kind == I64 || t.Unsigned() > 0 }

// Unsigned gives the bits of a type for numbers that are never negative, and 0
// for any other type.
func (t *Type) Unsigned() int {
	if t.Kind == U64 {
		return 64
	}
	return t.Narrow()
}

// Most gives the largest number of a type whose numbers are never negative.
func (t *Type) Most() *big.Int {
	n := new(big.Int).Lsh(big.NewInt(1), uint(t.Unsigned()))
	return n.Sub(n, big.NewInt(1))
}

// Has says whether n is a number of the machine type t.
func (t *Type) Has(n *big.Int) bool {
	if t.Kind == I64 {
		return n.IsInt64()
	}
	return n.Sign() >= 0 && n.BitLen() <= t.Unsigned()
}

// Functions of floats, by the name that follows "float.". Each takes floats
// and gives one, but for those that Takes and Gives name. The empty name makes
// a float of a number.
type Function struct {
	Params       int
	Takes, Gives TypeKind
}

var Functions = map[string]Function{
	"":       {1, Int, Float},
	"abs":    {1, Float, Float},
	"sqrt":   {1, Float, Float},
	"floor":  {1, Float, Float},
	"ceil":   {1, Float, Float},
	"fma":    {3, Float, Float},
	"trunc":  {1, Float, Int},
	"isNan":  {1, Float, Bool},
	"bits":   {1, Float, U64},
	"ofBits": {1, U64, Float},
}

// Narrow gives the bits of a type for numbers that are kept in less memory
// than an i64 and never negative, and 0 for any other type.
func (t *Type) Narrow() int {
	switch t.Kind {
	case U8:
		return 8
	case U16:
		return 16
	case U32:
		return 32
	}
	return 0
}

// IsEnd says that t is an end of a channel.
func (t *Type) IsEnd() bool { return t.Kind == Sender || t.Kind == Receiver }

// IsView says that t lets one look at what someone else owns.
func (t *Type) IsView() bool { return t.Kind == Slice || t.Kind == Lent }
func (t *Type) IsSeq() bool  { return t.Kind == List || t.Kind == Slice || t.Kind == Vec }

// meantText is the name of bytes in promises.
const meantText = "list[u8']"

// Logic returns the type's mathematical counterpart, which proofs reason about.
func (t *Type) Logic() *Type {
	switch {
	case t.Kind == Int:
		return t
	case t.IsInt():
		return &Type{Kind: Int, Octet: t.Kind == U8}
	case t.IsSeq():
		return &Type{Kind: List, Elem: t.Elem.Logic()}
	case t.Kind == Coroutine || t.Kind == Lent:
		return t.Elem.Logic()
	case t.IsEnd() || t.Kind == Atomic:
		return &Type{Kind: t.Kind, Elem: t.Elem.Logic()}
	case t.Kind == Named && t.Spec != "":
		args := make([]*Type, len(t.Args))
		for i, a := range t.Args {
			args[i] = a.Logic()
		}
		return &Type{Kind: Named, Name: t.Spec, Args: args}
	}
	return t
}

func Same(a, b *Type) bool { return a.String() == b.String() }

type Kind uint8

const (
	Num Kind = iota
	Truth
	Text // a byte string; Name holds the bytes
	Var
	Old
	Neg
	Not
	Add
	Sub
	Mul
	Div
	Mod
	BitAnd // operations on whole numbers as rows of bits, in code that runs
	BitOr
	BitXor
	Shl
	Shr
	Eq
	Ne
	Lt
	Le
	And
	Or
	Cond
	Call    // a def in a proof, an fn in code that runs
	Method  // Name called on Args[0]; checking makes it a Call or a Builtin
	With    // Args[0] with the fields in Arms replaced; checking makes it a Make
	Builtin // an operation of the language on Args[0], such as push
	Hash    // a number that depends only on the value of Args[0]
	Holds   // the always clauses of the type of Args[0]
	Model   // what the value of Args[0] stands for in specifications
	Index
	SliceOf
	Len
	Size
	Set
	Concat
	ListOf // the elements in Args
	Make   // a value of a declared type, variant Variant
	Field  // field Index of variant Variant
	Shown  // the value that the view Args[0] shows
	Is     // tests for variant Variant
	LetIn  // binds Name to Args[0] in Args[1]
	Case   // Args[0] is matched, Arms choose the result
	Borrow // Mut says how
	Fit    // a number that must be shown to fit in fewer bits
	Real   // a float; Num holds its bits and Name its text
	Math   // the function Name of floats
	All
	Any
	Total  // a sum over a range or a list; checking makes it a Call
	Each   // a list made with for; checking makes it a Call in promises and proofs
	Lambda // a function without a name: Arms[0] has its parameters and its body; checking makes it a Make
	// Start is the call Args[0] as a coroutine, which has no name if Index is
	// NoName.
	Start
	// Channel makes a channel with room for Args[0] messages and gives both ends.
	Channel
	Publish // makes an Atomic with the Shared in Args[0]
	Try     // the value in Args[0]; reading a function makes it a match
	Format  // a text made of the texts and numbers in Args; checking joins them
	Leave   // in the place of a value of a case: the function returns, with Args[0] if it gives a value; checking makes it a statement
	Table   // a Map or a Set, as Name says, that is written out: Args are its keys, each before its value, or its values; checking makes it a Call
)

// Got is the message in what receiving one gives.
const Got = ".got"

// Loose is the list of the coroutines that a function started without a name.
const Loose = ".loose"

// NoName is the Index of a Start whose coroutine has no name.
const NoName = 1

// Fixed gives the number, or the bits of the float, that e is in every run,
// or nil. Checking leaves no names of constants.
func (e *Expr) Fixed() *big.Int {
	switch {
	case e.Kind == Num || e.Kind == Real:
		return e.Num
	case e.Kind == Fit:
		return e.Args[0].Fixed()
	case e.Kind == Neg && e.Args[0].Kind == Num:
		return new(big.Int).Neg(e.Args[0].Num)
	}
	return nil
}

// Repeats says that e adds a part of a list to the end of the same list.
func (e *Expr) Repeats() bool {
	if e.Kind != Builtin || e.Name != "append" {
		return false
	}
	from := e.Args[1]
	for from.Kind == SliceOf || from.Kind == Borrow {
		from = from.Args[0]
	}
	return from.within(e.Args[0].Args[0])
}

// within says that two expressions are the same field of the same variable.
func (e *Expr) within(o *Expr) bool {
	if e.Kind != o.Kind || e.Name != o.Name || e.Variant != o.Variant || e.Index != o.Index {
		return false
	}
	return e.Kind == Var || e.Kind == Field && e.Args[0].within(o.Args[0])
}

// Table says that e is a list of fixed numbers, which is part of the program
// and takes no time to make.
func (e *Expr) Table() bool {
	return e.Kind == ListOf && len(e.Args) > 0 && !slices.ContainsFunc(e.Args, func(a *Expr) bool { return a.Fixed() == nil })
}

// Expr is an expression. All and Any bind Name; their Args are [body],
// [list, body] or [low, high, body]. Total and Each are the same, with a
// condition before the body if Index is 1.
type Expr struct {
	Kind Kind
	Mut  bool
	Move bool
	// Apart says that what the Shared in Args[0] has changes here, so that it needs
	// a value that no other one has.
	Apart bool
	// Wraps says that a number counts only up to a multiple of 2^64, or that
	// this remainder is taken here, or the quotient.
	Wraps bool
	// Echo says that this call only says what the code with its name gives.
	Echo bool
	// Spells says that this call adds a part to a text with values. Claims then have
	// what the text is so far, in the words of a promise, and not a name for it.
	Spells  bool
	Pos     Pos
	Type    *Type
	Name    string
	Num     *big.Int
	Args    []*Expr
	Variant int
	Index   int
	Arms    []*Arm
	// Means says what code that goes over a list computes, as a promise would
	// say it, and then what it does so for each element.
	Means []*Expr
	// Targs are type arguments that the program text gives.
	Targs []*Type
}

// Endless says that a loop with this condition is left only by a return.
func (e *Expr) Endless() bool { return e.Kind == Truth && e.Name == "True" }

// Filters says that a list made with for skips elements. Its condition stands
// ahead of what it makes of each.
func (e *Expr) Filters() bool { return e.Index == Filtered }

// Filtered marks a sum or a list that skips what its condition refuses.
const Filtered = 1

// When takes a claim of the form not a or b apart into a and b, as all(b for x in xs if a) makes it
// of each x. It gives nil for any other.
func (e *Expr) When() (when, then *Expr) {
	if e.Kind == Or && e.Args[0].Kind == Not {
		return e.Args[0].Args[0], e.Args[1]
	}
	return nil, nil
}

// Arm is one case of a match. Binds names the variant's fields, "_" for none.
type Arm struct {
	// Drawn says that it comes from patterns within patterns, which leave names out.
	Drawn   bool
	Pos     Pos
	Name    string
	Variant int
	Binds   []string
	Result  *Expr
	Body    []*Stmt
	// Pattern is there for a case that is more than a constructor with names
	// for its fields, and Guard for one with a condition. Checking makes a match
	// without them.
	Pattern *Pattern
	Guard   *Expr
}

// Pattern is what a value has to look like.
type Pattern struct {
	Kind PatternKind
	Pos  Pos
	Name string     // of the constructor, or of what is named
	Of   []*Pattern // for the fields, or the alternatives
	Is   *Expr
}

type PatternKind uint8

const (
	Anything PatternKind = iota // which has the name Name, if that is not empty
	Made                        // by the constructor Name
	Equal                       // to Is
	Either                      // of Of
)

type Mode uint8

const (
	Own Mode = iota
	Ref
	MutRef
)

type Param struct {
	Name string
	// Said is the name that a field has outside of the program, if it is another.
	Said string
	Type *Type
	Mode Mode
	// Default is what a parameter is where a call does not give it, or nil.
	Default *Expr
	// Private fields belong to the module of their type, or to its methods.
	Private bool
	// Wider is the type of a parameter that holds all that the promise admits,
	// if this one does not.
	Wider *Type
	// Ghost says that the parameter or field exists only in proofs.
	Ghost bool
	// Boxed says that a field may hold a value of the type that it is part of.
	// So it lies in memory of its own.
	Boxed bool
	// Free says that the type of this parameter is a type parameter of which its
	// declaration asks nothing.
	Free bool
	// Known is the type of a parameter of a law or a lemma as its declaration has it, with the
	// type parameters, or nil if there are none. Its proof was made for these, so this type
	// alone says what the proof assumed.
	Known *Type
}

// Variant is a case of a type. A field with the mode Ref lends the value of a
// variable, which goes on to own its memory.
type Variant struct {
	Name   string
	Said   string // the name outside of the program, if it is another
	Fields []Param
}

// TypeDecl declares a struct, which has one variant of the same name, or an
// enum. Logic holds mathematical field types, Machine the stored ones; Machine
// is nil for a type that only proofs use.
type TypeDecl struct {
	Pos     Pos
	Name    string
	Struct  bool
	Logic   []Variant
	Machine []Variant
	// Opaque stands for any type at all, where generic code is checked.
	Opaque bool
	// Mixed says that it is an interface used as a type. Machine has a case for
	// each type whose values it may be, and proofs know nothing of them.
	Mixed bool
	// Speaks has, for an opaque function, the types that it takes and gives.
	Speaks []*Type
	// Owned says that a value looks into no memory but its own.
	Owned bool
	// Shared says that this is Shared: many owners may have the same value, which
	// is freed with the last one.
	Shared bool
	// Always holds of every value that code outside the type's methods can
	// see. Model is what specifications take a value for. Both speak of self.
	Always []*Expr
	Model  *Expr
	// Meant is what Always says of what a value stands for, where an impl stores it in another way.
	Meant []*Expr
	// Leaves says that giving up a value may do something outside of the program.
	Leaves bool
	// Drop names the method that runs when a value is given up, such as one that
	// closes a connection. Such a value has one owner, like memory.
	Drop string
	// Lends names, for nameless functions that are only lent, the one that computes them,
	// if it is Lent.
	Lends string
	// told has the fields that tell what a value stands for, once somebody asked.
	told *told
}

// Def is a total function of the specification language. Checks hold for each
// of its results, which they call ResultName.
type Def struct {
	Pos        Pos
	Name       string
	Params     []Param
	Result     *Type
	ResultName string
	// Requires says where the checks hold, which they say as well. It is there
	// where the def itself may hold only within it. Partial says that there are
	// such checks, also where they were not needed so far.
	Requires  []*Expr
	Partial   bool
	Checks    []*Expr
	Decreases []*Expr
	Body      *Expr
	// Sense computes it where a program is tried and not proved. Proofs do not
	// know it.
	Sense *Expr
	// Opaque says that other modules go by its checks and the laws for it.
	Opaque bool
	// Steady says that the def stands for what a function gives.
	Steady bool
	Group  int
	Module string
	Ghost  bool
	// Instance says that this is generic code for particular types, which was
	// checked for all types at once, as the def Generic.
	Instance bool
	Generic  string
	// Asked says that it was made because a proof speaks of it, so the module it
	// belongs to was proved without it.
	Asked bool
	// Lent says that it is a nameless function in a circle of calls. That those within it
	// get smaller is shown wherever one is made.
	Lent bool
	// Constant says that it is the value of a constant.
	Constant bool
	// Offered says that others may use it although nothing at hand does: it has pub, or
	// is a method of a type that has pub or implements an interface.
	Offered bool
	// Gathers says that it was written for a sum or a list made with for.
	Gathers bool
	// Circular has the defs in the invariants of its parameters that rest on it in turn, so
	// it cannot rest on them.
	Circular []string
	Lemmas   []*Lemma
}

// Lemma is a fact about a def that proofs use on their own. It speaks of
// calls whose argument Arg has a certain form: ListOf for a list with one more
// element, Concat for the start of two lists joined, Add for both of them, Set
// or SliceOf.
type Lemma struct {
	Fn   *Fn
	Arg  int
	Form Kind
	// About names the def that it is a fact about, if that is another one than the def that
	// has it, which comes last of those that the fact speaks of. List then names the def that
	// gives the list.
	About, List string
	// Through names the def that goes through that list itself.
	Through string
	// Tells says that it gives all that the def does with such a list.
	Tells bool
}

// Spec states what an implementation must do, either by computing the answer
// (Returns) or by checking one (Checks). A law has no result: it states what
// holds for all inputs, and a proof fn shows it.
type Spec struct {
	Pos      Pos
	Name     string
	Law      bool
	Params   []Param
	Result   Param
	Requires []*Expr
	Returns  *Expr
	Checks   []*Expr
	// Decreases is for a spec that computes its answer by recursion.
	Decreases []*Expr
	Instance  bool
	// Public says that other modules know it.
	Public bool
	// Met says that an impl for particular types does for all.
	Met bool
	// Steady says that a def without a body stands for what it gives.
	Steady bool
	// About names the def of which a law is known wherever a proof meets it.
	About string
}

type StmtKind uint8

const (
	Let StmtKind = iota
	Assign
	Do
	If
	While
	Match
	Block
	Assert
	Return
	Break
	Continue
	Free
	For  // a loop over a list or a channel, for the names in Arms[0]; checking makes it a While
	Lead // goes on with the Else of the If around it that has this Name and Leads
)

type Stmt struct {
	Kind  StmtKind
	Ghost bool
	Mut   bool
	// Move says that a match moves the fields out of its subject. Try says that
	// it stands for a try, and Within that this one is part of an expression.
	Move   bool
	Try    bool
	Within bool
	// DropOld says that an assignment replaces a live value that owns memory.
	DropOld bool
	// Parts says how many values the one of a Let is taken apart into, by the
	// statements after it, or 0.
	Parts int
	// Later says that a Let has no value yet: each case of the match after it
	// gives one, with an Assign that is First.
	Later, First bool
	// Alias says that a Let gives one more name to the variable in Expr.
	Alias bool
	// Shows says that a Let gives an element of a list, or a view of it.
	Shows bool
	// Hears says that this is the loop over what a channel gives, which nobody
	// shows to end.
	Hears bool
	// Counts says that this goes on to the next element of a for loop, at the end of
	// a round or ahead of a Continue. No program text has it, so where a round
	// never comes there, it is left out.
	Counts bool
	// Leads says that an If asks nothing: Then runs, and Else where a Lead in it goes there.
	// So the steps of a case that several ways come to are there once. Nothing changes ahead
	// of a Lead.
	Leads bool
	// Index says that a Let is the place in what a for loop goes over. Only the loop
	// moves it on: what takes the elements out of a list takes the next one each
	// time, and that is the one at this place.
	Index bool
	Pos   Pos
	Name  string
	Type  *Type
	Place *Expr
	Expr  *Expr
	Then  []*Stmt
	Else  []*Stmt
	// Runs is what a program does in the place of a Let, if that is not to work out Expr,
	// which only says what it gives.
	Runs       []*Stmt
	Arms       []*Arm
	Invariants []*Expr
	Decreases  []*Expr
	// Drops names the variables whose memory is freed: by Return, Break and
	// Continue before they leave, by Free in place, and by Assign before the
	// variable gets its new value. "p/a" is what is left of p in its field a.
	Drops []string
}

type Fn struct {
	Pos  Pos
	Name string
	// Asks says in words what its require lines do, for whoever does not see that
	// it is called.
	Asks  string
	Proof bool
	// Wide says of a proof that it is there for what an interface asks, which generic code
	// uses for all values of a type, also those that break its invariant.
	Wide bool
	// Promised says that it is what an interface asks for. Generic code calls it and knows nothing of
	// its type, so nobody shows there what always holds of a ghost parameter.
	Promised   bool
	Params     []Param
	Result     *Type
	Implements *Spec
	Requires   []*Expr
	Ensures    []*Expr
	Decreases  []*Expr
	Body       []*Stmt
	Group      int
	Lent       bool // as that of a Def
	Module     string
	Calls      []string // functions and proofs that it uses
	// Locals holds every variable that exists at run time. A match binds an
	// aggregate field by reference.
	Locals map[string]Param
	// From names the parameters that a returned view may look into.
	From []string
	// Looks says where views can look after a call: those in what the function gives,
	// under "", and those in each parameter that changes, under its name. There, "p"
	// is the memory that the parameter p lends, and "^p" is where the views in there
	// look. It is nil where that is not known, and then it may be all of From.
	Looks map[string][]string
	// Self is the type that this is a method of, Private a method that only
	// other methods may call, and Extern one without a body: an interface
	// promises it, or the operating system does it.
	Self     string
	Private  bool
	Extern   bool
	Instance bool
	// Mistaken says that it has no body because there is a mistake in it, which is told.
	Mistaken bool
	// On says for each target how an extern function is reached there. It is nil
	// for those that the compiler itself makes. Slow says that such a call may
	// take long, so that other coroutines go on meanwhile.
	On   map[string]Entry
	Slow bool
	// Embeds says that it gives a file of the package, which is as long as it
	// promises.
	Embeds bool
	// Known says of a function that an interface promises that promises can
	// speak of it, so that it has a value for all that it is given.
	Known bool
	// Talks says that the function itself sends or receives, so that it may
	// wait for ever.
	Talks bool
	// Varies says that it reads or replaces what an Atomic has, so that it may give
	// something else each time.
	Varies bool
	// Hears says that it has a loop over what comes, which nobody showed to end.
	Hears bool
	// Asked says that this code was made because other code calls it, so the
	// module it belongs to was proved without it.
	Asked bool
	// Constant says that it gives the value of a constant, or a view of it, which is
	// worked out when the program is built.
	Constant bool
	// Acts says whether a call does something outside of the program.
	Acts Acting
	// Missing says that nobody has proved this law yet. Others may use it, and
	// nothing is built of a program that has one.
	Missing bool
}

// Acting says what is known of whether a function does something outside of the
// program, as effects.Effect tells.
type Acting uint8

const (
	Quiet  Acting = iota
	MayAct        // it calls what an interface promises, and that does not tell
	DoesAct
)

// EffectsName is what promises and proofs call the list of all that a call did
// outside of the program.
const EffectsName = "effects"

// Reads says that e reads the variable with this name.
func (e *Expr) Reads(name string) bool {
	return e != nil && (e.Kind == Var && e.Name == name || slices.ContainsFunc(e.Args, func(a *Expr) bool { return a.Reads(name) }) ||
		slices.ContainsFunc(e.Arms, func(a *Arm) bool { return a.Result.Reads(name) }))
}

// The targets that programs are built for: a system and a processor.
const (
	MacOS    = "macos-arm64"
	Linux    = "linux-arm64"
	LinuxX86 = "linux-x86-64"
)

// Targets lists them all.
var Targets = []string{MacOS, Linux, LinuxX86}

// Entry is where the system takes a call: the number of a system call, or the
// name of a function, which the system's library has unless another one is named.
type Entry struct {
	Number  int
	Symbol  string
	Library string
}

// The names of truths that depend on the target, and on whether the program has a channel or a coroutine that may fail alone, or calls another library
// than the system's. A proof knows nothing of them, so what is proved holds either way.
const (
	OnLinux       = "linux"
	OnX86         = "x86"
	WithChannels  = "channels"
	WithGuards    = "guards"
	WithLibraries = "libraries"
)

// Settled lists them.
var Settled = []string{OnLinux, OnX86, WithChannels, WithGuards, WithLibraries}

// Settled says that e is one of these.
func (e *Expr) Settled() bool {
	return e.Kind == Truth && slices.Contains(Settled, e.Name)
}

// Output is the parameter whose final value is the function's result, when it
// returns none.
func (f *Fn) Output() Param {
	for _, p := range f.Params {
		if p.Mode == MutRef {
			return p
		}
	}
	return Param{}
}

// Foreign says that a file is not one of the package at hand.
func Foreign(file string) bool {
	return strings.HasPrefix(file, "std/") || strings.HasPrefix(file, "../") || strings.Contains(file, "@")
}

type Program struct {
	Types []*TypeDecl
	Defs  []*Def
	Specs []*Spec
	Fns   []*Fn

	// Uses names the modules that each module uses.
	Uses map[string][]string
	// Effects is the type of the list of what a function did outside of the program,
	// or nil if no code at hand speaks of it.
	Effects *Type
	// Main is what the system calls, if this is a program.
	Main *Fn
	// Bits is ahead of the names of the defs of std::math::bits, which say what
	// the operations on bits mean.
	Bits string
	// Coroutines is ahead of the names of the functions of the scheduler.
	Coroutines string
	// Fixed has the constants that were worked out, for all who ask for them.
	Fixed *sync.Map

	types map[string]*TypeDecl
	defs  map[string]*Def
	fns   map[string]*Fn
	lists map[string]*Expr
}

func (p *Program) Index() {
	if p.lists == nil {
		p.lists = map[string]*Expr{}
	}
	p.types, p.defs, p.fns, p.Fixed = map[string]*TypeDecl{}, map[string]*Def{}, map[string]*Fn{}, &sync.Map{}
	for _, t := range p.Types {
		p.types[t.Name] = t
	}
	for _, d := range p.Defs {
		p.defs[d.Name] = d
		for _, l := range d.Lemmas {
			p.fns[l.Fn.Name] = l.Fn
		}
	}
	for _, f := range p.Fns {
		p.fns[f.Name] = f
	}
}

func (p *Program) AddType(d *TypeDecl) {
	p.Types = append(p.Types, d)
	p.types[d.Name] = d
}

func (p *Program) AddDef(d *Def) {
	if p.defs[d.Name] != nil {
		panic("two defs are named " + d.Name) // calls would be counted as those of the other
	}
	p.Defs = append(p.Defs, d)
	p.defs[d.Name] = d
}

func (p *Program) AddFn(f *Fn) {
	p.Fns = append(p.Fns, f)
	p.fns[f.Name] = f
}

// Replace puts f in the place of the function at i, which has its name.
func (p *Program) Replace(i int, f *Fn) { p.Fns[i], p.fns[f.Name] = f, f }

// Closed says that a module in the directory home cannot name all fields of the type, and
// knows its values by what they stand for.
func (d *TypeDecl) Closed(home string) bool {
	return d.Model != nil && path.Dir(d.Pos.File) != home && slices.ContainsFunc(d.Logic, func(v Variant) bool {
		return slices.ContainsFunc(v.Fields, func(f Param) bool { return f.Private })
	})
}

// Lemma makes f known by name, though it is no part of the program.
func (p *Program) Lemma(f *Fn) { p.fns[f.Name] = f }

// Meaning says what a value of type t, named self, stands for. It gives nil if
// the value stands for itself.
func (p *Program) Meaning(t *Type) *Expr {
	switch {
	case t.Kind == Lent:
		return p.Meaning(t.Elem)
	case t.Kind == Named:
		return p.types[t.Name].Model
	case t.IsSeq():
		return p.lists[t.Elem.Logic().String()]
	}
	return nil
}

// ListsMean says what the lists of type t stand for.
func (p *Program) ListsMean(t *Type, means *Expr) { p.lists[t.Elem.Logic().String()] = means }

func (p *Program) Type(name string) *TypeDecl { return p.types[name] }
func (p *Program) Def(name string) *Def       { return p.defs[name] }
func (p *Program) Fn(name string) *Fn         { return p.fns[name] }

// Sure says that a call of f is sure to end. Every loop and every circle of
// calls was shown to, but for a loop that waits. What the system does was not,
// nor what some type does that is not known here, unless promises can speak of
// it, nor what waits for a channel, nor the coroutines that a function is
// given, which it may wait for.
func (p *Program) Sure(f *Fn) bool { return p.sure(f, map[string]bool{}) }

func (p *Program) sure(f *Fn, seen map[string]bool) bool {
	if f.Extern && !f.Known && !f.Mistaken || f.Talks || f.Hears || slices.ContainsFunc(f.Params, func(q Param) bool { return q.Type.Coroutines() }) {
		return false
	}
	seen[f.Name] = true
	for _, n := range f.Calls {
		if next := p.Fn(n); next != nil && !next.Proof && !seen[n] && !p.sure(next, seen) {
			return false
		}
	}
	return true
}

// Varies says that a call of f may read or replace what other coroutines
// replace.
func (p *Program) Varies(f *Fn) bool { return p.varies(f, map[string]bool{}) }

func (p *Program) varies(f *Fn, seen map[string]bool) bool {
	if f.Varies {
		return true
	}
	seen[f.Name] = true
	return slices.ContainsFunc(f.Calls, func(n string) bool {
		next := p.Fn(n)
		return next != nil && !next.Proof && !seen[n] && p.varies(next, seen)
	})
}

func (p *Program) Spec(name string) *Spec {
	for _, s := range p.Specs {
		if s.Name == name {
			return s
		}
	}
	return nil
}

// Owns says whether a value of type t holds memory that must be freed, and so
// moves instead of being copied.
func (p *Program) Owns(t *Type) bool { return p.owns(t, map[string]bool{}) }

// owns keeps in within the types that it has met, and whether it is still
// inside them. A type inside itself has parts in memory of their own.
func (p *Program) owns(t *Type, within map[string]bool) bool {
	if t.Kind == Vec || t.Kind == Coroutine || t.IsEnd() || t.Kind == Atomic {
		return true
	}
	if t.Kind != Named {
		return false
	}
	if in, seen := within[t.Name]; seen {
		return in
	}
	within[t.Name] = true
	defer func() { within[t.Name] = false }()
	if d := p.types[t.Name]; d.Opaque || d.Shared || d.Drop != "" {
		return true
	}
	for _, v := range p.types[t.Name].Machine {
		for _, f := range v.Fields {
			if f.Mode != Ref && !f.Ghost && p.owns(f.Type, within) {
				return true
			}
		}
	}
	return false
}

// Views says whether a value of type t holds references to memory that
// something else owns.
func (p *Program) Views(t *Type) bool { return p.views(t, map[string]bool{}) }

func (p *Program) views(t *Type, seen map[string]bool) bool {
	switch {
	case t.Kind == Slice || t.Kind == Lent || t.Kind == Coroutine: // a coroutine may read what others own
		return true
	case t.Kind == Vec:
		return p.views(t.Elem, seen)
	case t.Kind != Named || seen[t.Name]:
		return false
	}
	seen[t.Name] = true
	d := p.types[t.Name]
	if d.Opaque {
		return !d.Owned
	}
	for _, v := range d.Machine {
		for _, f := range v.Fields {
			if f.Mode == Ref || !f.Ghost && p.views(f.Type, seen) {
				return true
			}
		}
	}
	return false
}

// Coroutines says whether a value of type t is a coroutine or holds some.
func (t *Type) Coroutines() bool {
	return t.Kind == Coroutine || t.Elem != nil && t.Elem.Coroutines() || slices.ContainsFunc(t.Args, (*Type).Coroutines)
}

// Ends says whether a value of type t is an end of a channel or holds some.
// Of a type of which nothing is known it says no.
func (p *Program) Ends(t *Type) bool {
	return p.within(t, (*Type).IsEnd, map[string]bool{})
}

// Sends says whether a value of type t is or holds an end that sends.
func (p *Program) Sends(t *Type) bool {
	return p.within(t, func(t *Type) bool { return t.Kind == Sender }, map[string]bool{})
}

// Generic says whether some of these types have a part that stands for any type.
func (p *Program) Generic(types ...*Type) bool {
	return slices.ContainsFunc(types, func(t *Type) bool {
		if t.Elem != nil {
			return p.Generic(t.Elem)
		}
		return t.Kind == Named && (p.types[t.Name].Opaque && !p.types[t.Name].Mixed || p.Generic(t.Args...))
	})
}

// Closes says whether a value of type t is one that something is done with when
// it is given up, or holds some.
func (p *Program) Closes(t *Type) bool {
	return p.within(t, func(t *Type) bool { return t.Kind == Named && p.types[t.Name].Drop != "" }, map[string]bool{})
}

// Single says whether a copy of a value of type t would need another one of
// something of which there is only one. A copy of a Shared is one more owner.
func (p *Program) Single(t *Type) bool {
	var single func(t *Type, seen map[string]bool) bool
	single = func(t *Type, seen map[string]bool) bool {
		if t.Kind == Named && p.types[t.Name].Shared {
			return false
		}
		if t.Kind == Atomic || t.Kind == Named && p.types[t.Name].Drop != "" {
			return true
		}
		if t.IsSeq() || t.Kind == Coroutine || t.Kind == Lent {
			return single(t.Elem, seen)
		}
		if t.Kind != Named || seen[t.Name] {
			return false
		}
		seen[t.Name] = true
		return slices.ContainsFunc(p.types[t.Name].Machine, func(v Variant) bool {
			return slices.ContainsFunc(v.Fields, func(f Param) bool { return !f.Ghost && single(f.Type, seen) })
		})
	}
	return single(t, map[string]bool{})
}

// Atomic says whether a value of type t is or holds a place that coroutines
// replace the value of.
func (p *Program) Atomic(t *Type) bool {
	return p.within(t, func(t *Type) bool { return t.Kind == Atomic }, map[string]bool{})
}

// Receives says whether a value of type t is or holds an end that receives.
func (p *Program) Receives(t *Type) bool {
	return p.within(t, func(t *Type) bool { return t.Kind == Receiver }, map[string]bool{})
}

// Partial says whether a value of type t is or holds a struct with a field that
// exists only in proofs, so that its memory does not tell all that it is.
func (p *Program) Partial(t *Type) bool {
	return p.within(t, func(t *Type) bool {
		return t.Kind == Named && slices.ContainsFunc(p.types[t.Name].Machine, func(v Variant) bool {
			return slices.ContainsFunc(v.Fields, func(f Param) bool { return f.Ghost })
		})
	}, map[string]bool{})
}

// Unseen says that the argument i of e exists only in proofs.
func (p *Program) Unseen(e *Expr, i int) bool {
	switch e.Kind {
	case Call:
		return p.Fn(e.Name).Params[i].Ghost
	case Make:
		m := p.types[e.Type.Name].Machine
		return m != nil && m[e.Variant].Fields[i].Ghost
	}
	return false
}

// within looks for a type among those of the parts of a value. What a channel
// carries is no part of its ends.
func (p *Program) within(t *Type, is func(*Type) bool, seen map[string]bool) bool {
	switch {
	case is(t):
		return true
	case t.IsSeq() || t.Kind == Coroutine || t.Kind == Lent:
		return p.within(t.Elem, is, seen)
	case t.Kind != Named || seen[t.Name]:
		return false
	}
	seen[t.Name] = true
	for _, v := range p.types[t.Name].Machine {
		for _, f := range v.Fields {
			if !f.Ghost && p.within(f.Type, is, seen) {
				return true
			}
		}
	}
	return false
}

// Holds says whether a value of type t has a part of some type.
func (p *Program) Holds(t *Type, is func(*Type) bool) bool {
	return p.within(t, is, map[string]bool{})
}

// PartOf stands between a variable and its field in the name of a part.
const PartOf = "/"

// Part finds the variable that something in Drops belongs to, which fields lead
// to it from there, and its type.
func (p *Program) Part(f *Fn, name string) (root string, fields []int, t *Type) {
	path := strings.Split(name, PartOf)
	t = f.Locals[path[0]].Type
	for _, n := range path[1:] {
		of := p.Type(t.Name).Machine[0].Fields
		i := slices.IndexFunc(of, func(q Param) bool { return q.Name == n })
		fields, t = append(fields, i), of[i].Type
	}
	return path[0], fields, t
}

// Root returns the variable a place starts from, or nil when e is no place.
func Root(e *Expr) *Expr {
	for e.Kind == Field || e.Kind == Index || e.Kind == Shown {
		e = e.Args[0]
	}
	if e.Kind == Var {
		return e
	}
	return nil
}

type Diagnostic struct {
	Pos      Pos    `json:"position"`
	Code     string `json:"code"`
	Message  string `json:"message"`
	Function string `json:"function,omitempty"`
	Goal     string `json:"goal,omitempty"`
	// Raw is the goal as the search for repairs reads it, with the states of variables.
	Raw string `json:"-"`
	// Measure is what an induction for it would go by.
	Measure string `json:"-"`
	// Said is what the goal says with a function that an interface promises, and after it what
	// is known of the same interface. Calls has the calls ahead of which a variable had
	// another value than now.
	Said  []Said `json:"-"`
	Calls []Pos  `json:"-"`
	// Note is what the library says about the goal.
	Note           string   `json:"note,omitempty"`
	Facts          []string `json:"facts,omitempty"`
	Counterexample string   `json:"counterexample,omitempty"`
	// Weak says that no proof can show it, because of what another function leaves open.
	Weak string `json:"weak,omitempty"`
	// Lacks says that a function of a spec allows inputs for which what it says goes wrong,
	// and with which require it would not.
	Lacks string `json:"lacks,omitempty"`
	// Require is that line for the declaration at Line, or nil if it is not known.
	Require *Edit `json:"-"`
	// Write is how what is missing begins, such as the impl of a function.
	Write string `json:"write,omitempty"`
	// Ahead has lines that settle what is wrong if they stand ahead of the line at Pos.
	Ahead string `json:"ahead,omitempty"`
	// Edits are lines that make the package pass, together with those of the others.
	Edits []Edit `json:"edits,omitempty"`
}

// Said is a claim that calls a function of an interface, which is declared at At. Args begins
// with the value that it is a method of. Each is written as the program can write it at the
// place of the claim, with {x 2} for what the variable x held ahead of the call 2, or is "" if
// it has no words for it.
type Said struct {
	At   Pos
	Name string
	Args []string
}

// Edit is text to put ahead of a line, or in its place. Lines count as they are before any
// edit.
type Edit struct {
	File string `json:"file"`
	Line int    `json:"line"`
	Text string `json:"text"`
	// Instead says that the line goes.
	Instead bool `json:"instead,omitempty"`
	// Together is the same number for all that make one edit, and 0 for one that stands
	// alone. A part of them is of no use, and may be wrong.
	Together int `json:"together,omitempty"`
}

func (d *Diagnostic) Error() string { return fmt.Sprintf("%s: %s: %s", d.Pos, d.Code, d.Message) }

// asStored says what the word impl ahead of a type means in a message that has the type without
// it too.
const asStored = "; code has a value as its impl stores it, which the word impl says here, and promises have what it stands for"

func Fail(pos Pos, code, format string, args ...any) {
	var types []*Type
	for _, a := range args {
		if t, ok := a.(*Type); ok && t != nil {
			types = append(types, t)
		}
	}
	apart := ""
	for i, a := range args {
		if t, ok := a.(*Type); ok && t != nil {
			text := t.beside(types)
			if text != t.Shown() && strings.Contains(text, "impl ") {
				apart = asStored
			}
			args[i] = text
		} else if s, ok := a.(string); ok && strings.HasSuffix(s, "]") {
			args[i] = shown.Replace(s)
		}
	}
	panic(&Diagnostic{Pos: pos, Code: code, Message: Plain(fmt.Sprintf(format, args...)) + apart})
}

// Turned and Taken are what a loop does that takes the elements out of a list. To proofs the
// list stays as it was, and Taken gives the element at a place. The program turns the list
// around once, and takes the last element of what is left in each round. So what is left is a
// list like any other, however the loop ends.
const (
	Turned = ".turned"
	Taken  = ".taken"
)

// StringName names the type of a text.
const StringName = "string"

// Void names the type of the value in an Ok that has nothing to tell, and
// that value, which no program writes.
const Void = "Void"

// Stored ends the internal name of a struct that has other fields than the
// type it stores.
const Stored = "~"

// Meaning begins the name of a def that says what a value of a type stands for.
const Meaning = "meaning of "

// OfParameter stands between a function and a parameter in the name of the constant
// that this is if a call does not give it.
const OfParameter = ":"

// ConstantNamed is how a message calls a constant by its name.
func ConstantNamed(name string) string {
	if of, param, ok := strings.Cut(name, OfParameter); ok {
		param, _, _ = strings.Cut(param, "'")
		return "the value that " + of + " has for " + param
	}
	return "the constant " + name
}

// AtHome stands behind Map and Set in the full names of what their modules declare besides
// the two, as Map'.Entry, because Map.Entry would be a method of the type.
const AtHome = "'"

// Several begins the names of the records that the language has for several values
// that a function gives. The number of these ends it.
const Several = "Results'"

// Written gives a constructor as programs write it. Only the compiler makes a Shared, for
// what they write as new.
func Written(name string) string {
	if name = Plain(name); name == "Shared" {
		return name + ".new"
	}
	return name
}

// Plain gives a text with names as programs write them.
func Plain(text string) string { return bracketed(plain.Replace(text)) }

// PlainName does this for the name of a type or a function, in which the compiler
// has words of its own for types of the language.
func PlainName(name string) string { return shown.Replace(Plain(name)) }

// bracketed writes several values and their types in round brackets, and nothing
// ahead of these.
func bracketed(text string) string {
	for {
		at := strings.Index(text, Several)
		if at < 0 {
			return text
		}
		before, rest := text[:at], text[min(at+len(Several)+1, len(text)):]
		if !strings.HasPrefix(rest, "[") {
			text = before + rest
			continue
		}
		depth, end := 0, 0
		for i := range len(rest) {
			if rest[i] == '[' {
				depth++
			} else if rest[i] == ']' {
				if depth--; depth == 0 {
					end = i
					break
				}
			}
		}
		if end == 0 {
			return before + rest // the text was cut off
		}
		text = before + "(" + rest[1:end] + ")" + rest[end+1:]
	}
}

// Dot stands for a dot in the name of a nameless function, which is its text.
const Dot = "·"

var plain = strings.NewReplacer("Map"+AtHome+".", "Map.", "Set"+AtHome+".", "Set.", Stored, "", Dot, ".", meantText, "bytes", "u8'", "int", "vec[", "List[", "list[", "List[")

// Shown writes a type as programs write it, whether it is stored or meant.
func (t *Type) Shown() string { return PlainName(t.String()) }

// shown has the words that programs write for those of the compiler.
var shown = words{regexp.MustCompile(`\b(i64|float)\b`), map[string]string{"i64": "int", "float": "f64"}}

type words struct {
	any *regexp.Regexp
	by  map[string]string
}

func (w words) Replace(text string) string {
	return w.any.ReplaceAllStringFunc(text, func(old string) string { return w.by[old] })
}

// beside writes a type in a message that has others too. One that a program
// writes in the same way, and which is another one because a value is stored in
// another way than promises see it, is told apart by a word.
func (t *Type) beside(others []*Type) string {
	out := t.Shown()
	for _, o := range others {
		if Same(t, o) || o.Shown() != out {
			continue
		}
		if mine, its := t.withImpls(), o.withImpls(); mine != its {
			return mine
		}
		if t.String() != t.Logic().String() {
			return out + " as code stores it"
		}
	}
	return out
}

// withImpls writes a type with the word impl ahead of each name that stands
// for how an impl stores it.
func (t *Type) withImpls() string {
	return PlainName(impls.ReplaceAllString(t.String(), "impl $1"))
}

var impls = regexp.MustCompile(`([\pL\pN_.']+)` + Stored)

func Catch(d **Diagnostic) {
	if r := recover(); r != nil {
		var ok bool
		if *d, ok = r.(*Diagnostic); !ok {
			panic(r)
		}
	}
}
