// Package ir is the form in which programs are optimised: control flow graphs
// whose values are machine words that are computed once.
//
// Everything a function holds in variables, however large its type, is a set
// of words. Only the elements of sequences are in memory. What the language
// guarantees makes that memory simple to reason about: elements are never
// reached in two ways at once, nothing points into the middle of one, and
// proofs have shown that every index is in range and no sum overflows.
package ir

import (
	"fmt"
	"maps"
	"math"
	"math/bits"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

type Op uint8

const (
	None Op = iota
	Const
	Param // the parameter word Imm
	Phi
	Add
	Sub
	Mul
	High // the upper half of an unsigned product
	Div  // of numbers that are not negative
	Mod
	And
	Or
	Xor
	Shl
	Shr
	Asr // Args[0] moved to the right, where copies of its sign come in
	Neg
	Ror     // Args[0] turned Imm places to the right: a word if Size is 8, else the lower half, which is all of it
	Without // Args[0] without the bits of Args[1]
	XorRor  // Args[0] ^ Args[1] turned Imm places as by Ror
	Rev     // the Size bytes of Args[0] in the opposite order
	AddShl  // Args[0] + Args[1] << Imm
	MulAdd  // Args[0] * Args[1] + Args[2]
	MulSub  // Args[2] - Args[0] * Args[1]
	AddUlt  // Args[0], and 1 more if Args[1] is below Args[2], both taken as numbers without a sign
	AddWith // Args[0] + Args[1] + Args[2], of which the last is 0 or 1
	SubWith // Args[0] - Args[1] - Args[2]
	Over    // whether the sum or the difference Args[0], which comes right before, went beyond 64 bits
	Eq
	Ne
	Lt
	Le
	Ult
	Ule
	In      // whether Args[0] is below 64 and that bit, counted from the top, is set in Args[1]
	Select  // Args[1] if Args[0], else Args[2]
	Load    // from Args[0] + Args[1] << Shift + Imm; there may be no Args[1]
	Store   // Args[0] at Args[1] + Args[2] << Shift + Imm
	Data    // the address of the constant bytes Sym
	Static  // the address of what Sym says, as Laid reads it, which has places of its own in it
	Seed    // a number that is chosen when the program starts, or what the processor can do if Imm is 1
	Slot    // the address of Imm bytes in the frame
	Code    // the address of the function Sym
	Call    // of Sym
	Result  // word Imm of what Args[0] gives
	Alloc   // of Args[0] bytes
	Free    // of Args[1] bytes at Args[0]
	Grow    // room for Args[3] elements of Imm bytes in the memory Args[0] with length Args[1] and capacity Args[2]
	Copy    // Args[2] bytes from Args[1] to Args[0], where there is room for Args[3]
	Same    // whether Args[2] bytes at Args[0] and Args[1] are equal
	Digest  // a hash of Args[1] bytes at Args[0], begun with Args[2]
	Scan    // how many of Args[0] rounds pass Lane, given Size addresses and then other bytes; Shift is one of those below
	Map     // Args[0] rounds of Lane write their bytes to Args[1]
	Fill    // Args[0] elements of Imm bytes at Args[1] with Args[2]
	Fold    // adds Args[0] rounds of Lane to Args[1], and that sum each time to Args[2] if Shift is set
	Weave   // Args[0] rounds of all Lanes that hang together by More, each with one of the next Imm arguments: Into says what is done with it
	Decimal // the number that Args[0] bytes at Args[1] give if each counts ten times the next; at most 16
	Repunit // the number written as Args[0] ones, of which there are at most 16
	Mask    // which of the next 64 rounds of Lane, or Args[0] if there are fewer, are true; behind the first of them others may be said to be, and Shift may be Covered
	Low     // the place of the lowest bit that is set, 64 if there is none
	Clear   // how many bits are not set above the highest that is
	Ones    // how many bits are set
	Flip    // the bits in the opposite order
	Udiv    // of any words, taken as numbers without a sign
	Umod
	Start   // the state of memory when the function starts
	Machine // what the scheduler of coroutines does with the processor, as Sym says
	FAdd    // the operations on floats
	FSub
	FMul
	FDiv
	FNeg
	FAbs
	FSqrt
	FFloor
	FCeil
	FMA // Args[0] * Args[1] + Args[2], rounded once
	FOf // the float nearest to a number
	FLt // false when one of the two is NaN, as is FLe
	FLe
	FNaN  // whether Args[0] is NaN
	Trunc // the number that a float has before its point
	Plain // Args[0], where every NaN is the one that operations give
	Round // in a Lane, how many rounds were before
)

var names = [...]string{"none", "const", "param", "phi", "add", "sub", "mul", "high", "div", "mod", "and", "or", "xor", "shl", "shr", "asr", "neg",
	"ror", "without", "xorror", "rev", "addshl", "muladd", "mulsub", "addult", "addwith", "subwith", "over", "eq", "ne", "lt", "le", "ult", "ule", "in", "select", "load", "store", "data", "static", "seed", "slot", "code", "call", "result", "alloc",
	"free", "grow", "copy", "same", "digest", "scan", "map", "fill", "fold", "weave", "decimal", "repunit", "mask", "low", "clear", "ones", "flip", "udiv", "umod", "start", "machine",
	"fadd", "fsub", "fmul", "fdiv", "fneg", "fabs", "fsqrt", "ffloor", "fceil", "fma", "fof", "flt", "fle", "fnan", "trunc", "plain", "round"}

// Place is a statement of a function in the program text.
type Place struct {
	Fn  string
	Pos core.Pos
}

// Value is a word that an instruction computes, or a state of memory. There are
// more of them than of anything else, so its fields leave no gaps.
type Value struct {
	ID int
	Op Op
	// Half says that a Param, Result or Load is known to be below 2^32.
	Half bool
	// State marks a value that is a state of memory and takes no register.
	State bool
	// Carries marks a sum or a difference and the value behind it, an Ult or an
	// AddUlt, which asks whether the first went beyond 64 bits. Processors tell
	// so at once.
	Carries bool
	// Ranged marks an Ult that asks whether an index is in range. Args[1] is a
	// length then, which is never negative. That of another Ult can be any word.
	Ranged bool
	// near says that only the block of the value uses it, as far as thread knows.
	near bool
	// hit says that a read found the phi while it was being filled, so
	// something may point at it.
	hit bool
	// moves says that mend looks for uses of the value.
	moves bool
	Args  []*Value
	Imm   int64
	Sym   string
	Size  int // bytes that a Load or Store moves; 4 for arithmetic modulo 2^32
	Shift int
	// Mem is the state of memory that a Load reads. Loads of one address in
	// one state give one value, wherever they are.
	Mem   *Value
	Block *Block
	// Held is what the function holds during a Call, an Alloc or a Grow that may
	// fail.
	Held *Held
	// Lane is what a Scan, Map or Fold does with sixteen bytes at once.
	Lane *Lane
	// Place is the statement that the value was made for, or nil.
	Place *Place

	same *Value // set when another value takes this one's place
	uses int32
	// swept is the last sweep that found the value in use.
	swept int32
}

func (v *Value) String() string {
	var b strings.Builder
	fmt.Fprintf(&b, "v%d = %s", v.ID, names[v.Op])
	if v.Sym != "" {
		fmt.Fprintf(&b, " %q", v.Sym)
	}
	name := func(a *Value) {
		if a.Op == Const {
			fmt.Fprintf(&b, " %d", a.Imm)
		} else {
			fmt.Fprintf(&b, " v%d", a.ID)
		}
	}
	for _, a := range v.Given() {
		name(a)
	}
	if v.Imm != 0 || v.Op == Const {
		fmt.Fprintf(&b, " #%d", v.Imm)
	}
	if v.Shift != 0 {
		fmt.Fprintf(&b, " <<%d", v.Shift)
	}
	if v.Mem != nil {
		fmt.Fprintf(&b, " in v%d", v.Mem.ID)
	}
	if v.Held == nil {
		return b.String()
	}
	b.WriteString(", or")
	for _, a := range v.Held.Acts {
		fmt.Fprintf(&b, "\n      %d: %s %q #%d", a.Phase, [...]string{"release", "discard", "put", "give"}[a.Kind], a.Sym, a.N)
		for _, w := range a.Words {
			switch w.From {
			case Literal:
				fmt.Fprintf(&b, " %d", w.N)
			case Operand:
				name(v.Args[v.Held.From+w.Of])
			case Behind:
				b.WriteString(" at")
				name(v.Args[v.Held.From+w.Of])
				fmt.Fprintf(&b, "+%d", w.N)
			case Given:
				fmt.Fprintf(&b, " given %d", w.N)
			}
		}
	}
	return b.String()
}

// Block is straight code that ends in a choice between Succs by If, a jump to
// the only one of them, or, without any, a return of the words Out.
type Block struct {
	ID     int
	Phis   []*Value
	Values []*Value
	Preds  []*Block
	Succs  []*Block
	If     *Value
	Out    []*Value
	Cold   bool // seldom reached
	Depth  int  // how many loops it is in
	Tight  int  // if a small loop with no other one in it begins here, how many instructions it has

	facts  []fact // what a proof says of its values
	idom   *Block
	order  int
	first  int  // its number in the tree of dominators
	last   int  // the last number below it
	seen   int  // the walk that was here last
	split  bool // a copy leads around it, since the dominators were found
	dead   bool // nothing leads to it any more
	ring   int  // the same for blocks that lead to each other
	low    int  // while rings looks for these, the first open block that it leads to
	defs   map[int]*Value
	sealed bool
	open   map[int]*Value
	// starts stand for what nothing gave a value. They go ahead of Values, the
	// last one first, at once when the function is made, as one at a time would
	// move all the others each time.
	starts []*Value
}

type Func struct {
	Name   string
	Params int
	Blocks []*Block
	// Deep says that the function can call itself, so it must watch the stack.
	Deep bool
	// Helps says that Deep is only a guess, for code that has no name.
	Helps bool
	// Coroutine says that a coroutine begins here, whose stack may be just
	// large enough.
	Coroutine bool
	// Area is how many bytes at the bottom of the frame Slots and what calls
	// are given take.
	Area int64
	// Homes says that some allocations live in the frame, so a call at the end
	// cannot give up the frame ahead of it.
	Homes bool

	// lists has the memory of lists of bytes whose elements the program asks for, each
	// with the length that it has there: so many bytes are in that memory.
	lists [][2]*Value
	// cased has the words of what a case of a type holds, each with the block that is entered
	// only in this case. In another one the same word is something else.
	cased  map[*Value]*Block
	ids    int
	blocks int
	walks  int
	sweeps int32
}

// IDs is the last number that a value of the function has.
func (f *Func) IDs() int { return f.ids }

func (f *Func) String() string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s:\n", f.Name)
	for _, x := range f.Blocks {
		fmt.Fprintf(&b, " b%d (depth %d) from", x.ID, x.Depth)
		for _, p := range x.Preds {
			fmt.Fprintf(&b, " b%d", p.ID)
		}
		b.WriteString("\n")
		for _, v := range append(x.Phis[:len(x.Phis):len(x.Phis)], x.Values...) {
			fmt.Fprintf(&b, "  %s\n", v)
		}
		switch len(x.Succs) {
		case 0:
			b.WriteString("  return")
			for _, v := range x.Out {
				fmt.Fprintf(&b, " v%d", v.ID)
			}
		case 1:
			fmt.Fprintf(&b, "  to b%d", x.Succs[0].ID)
		default:
			fmt.Fprintf(&b, "  if v%d to b%d else b%d", x.If.ID, x.Succs[0].ID, x.Succs[1].ID)
		}
		b.WriteString("\n")
	}
	return b.String()
}

// builder adds code to a function. Variables have numbers, below zero for states
// of memory; the value of one in
// a block is found through the blocks before it, as in "Simple and Efficient
// Construction of Static Single Assignment Form" by Braun and others.
type builder struct {
	*Func
	cur    *Block
	here   *Place
	vars   int // how many variables there are for what thread takes apart
	limits Limits
	todo   []*Value // room for what sweep has still to look at
	table  []int32  // room for the table of renumber
	seen   []sighting
	// spare is a phi that turned out to have one value before anything pointed
	// at it, to be made again as the next one.
	spare *Value
}

func (b *builder) block() *Block {
	b.blocks++
	x := &Block{ID: b.blocks, defs: map[int]*Value{}}
	b.Blocks = append(b.Blocks, x)
	return x
}

func link(from, to *Block) {
	from.Succs = append(from.Succs, to)
	to.Preds = append(to.Preds, from)
}

// jump ends the current block and goes to x.
func (b *builder) jump(x *Block) {
	link(b.cur, x)
	b.cur = nil
}

func (b *builder) branch(c *Value, yes, no *Block) {
	if c = find(c); c.Op == Const {
		if c.Imm == 0 {
			yes = no
		}
		b.jump(yes)
		return
	}
	b.cur.If = c
	link(b.cur, yes)
	link(b.cur, no)
	b.cur = nil
}

// begin continues in x, which no more blocks lead to. If none do, the code that
// follows can never run and is dropped later.
func (b *builder) begin(x *Block) {
	b.seal(x)
	b.cur = x
}

func (b *builder) seal(x *Block) {
	x.sealed = true
	for _, n := range slices.Sorted(maps.Keys(x.open)) {
		b.fill(x.open[n], n)
	}
	x.open = nil
}

func (b *builder) write(n int, v *Value) {
	b.cur.defs[n] = v
}

func (b *builder) read(n int) *Value { return b.readIn(n, b.cur) }

func (b *builder) readIn(n int, x *Block) *Value {
	if v := x.defs[n]; v != nil {
		v.hit = true
		return find(v)
	}
	var v *Value
	switch {
	case !x.sealed:
		v = b.phi(x, n)
		if x.open == nil {
			x.open = map[int]*Value{}
		}
		x.open[n] = v
	case len(x.Preds) == 0:
		// Nothing gave the variable a value, so nothing uses the word either.
		v = &Value{ID: b.id(), Op: Start, State: n < 0, Block: x}
		x.starts = append(x.starts, v)
	case len(x.Preds) == 1:
		// Blocks on a straight way there keep no note, as there are many.
		from := x.Preds[0]
		for from.defs[n] == nil && from.sealed && len(from.Preds) == 1 {
			from = from.Preds[0]
		}
		v = b.readIn(n, from)
	default:
		phi := b.phi(x, n)
		x.defs[n] = phi
		b.fill(phi, n)
		v = find(phi)
		if v != phi && !phi.hit && x.Phis[len(x.Phis)-1] == phi {
			// Most phis are of this kind, so the memory goes to the next.
			x.Phis = x.Phis[:len(x.Phis)-1]
			b.spare = phi
		}
	}
	x.defs[n] = v
	return v
}

func (b *builder) id() int { b.ids++; return b.ids }

// lead puts the starts of each block ahead of its values.
func (f *Func) lead() {
	for _, x := range f.Blocks {
		if len(x.starts) > 0 {
			slices.Reverse(x.starts)
			x.Values = append(x.starts, x.Values...)
			x.starts = nil
		}
	}
}

func (b *builder) phi(x *Block, n int) *Value {
	v := b.spare
	if v == nil {
		v = &Value{}
	}
	b.spare = nil
	*v = Value{ID: b.id(), Op: Phi, Args: v.Args[:0], State: n < 0, Block: x}
	x.Phis = append(x.Phis, v)
	return v
}

func (b *builder) fill(phi *Value, n int) {
	for _, p := range phi.Block.Preds {
		phi.Args = append(phi.Args, b.readIn(n, p))
	}
	trivial(phi)
}

// trivial replaces a phi that has only one possible value.
func trivial(phi *Value) bool {
	var only *Value
	for _, a := range phi.Args {
		if a = find(a); a == phi || a == only {
			continue
		} else if only != nil {
			return false
		}
		only = a
	}
	if only == nil || phi.same != nil {
		return false
	}
	phi.same = only
	return true
}

func find(v *Value) *Value {
	for v.same != nil {
		v = v.same
	}
	return v
}

func (b *builder) emit(op Op, imm int64, args ...*Value) *Value {
	for i := range args {
		args[i] = find(args[i])
	}
	v := &Value{ID: b.id(), Op: op, Imm: imm, Args: args, Block: b.cur, Place: b.here}
	b.cur.Values = append(b.cur.Values, v)
	return v
}

func (b *builder) num(n int64) *Value { return b.emit(Const, n) }

func isConst(v *Value, n int64) bool { return v.Op == Const && v.Imm == n }

func power(n int64) (int64, bool) {
	return int64(bits.TrailingZeros64(uint64(n))), n > 0 && n&(n-1) == 0
}

func truth(b bool) int64 {
	if b {
		return 1
	}
	return 0
}

// compute gives the result of an operation on constants.
func compute(op Op, x, y int64) (int64, bool) {
	switch op {
	case Add:
		return x + y, true
	case Sub:
		return x - y, true
	case Mul:
		return x * y, true
	case Div:
		return x / max(y, 1), y > 0
	case Mod:
		return x % max(y, 1), y > 0
	case Udiv:
		return int64(uint64(x) / max(uint64(y), 1)), y != 0
	case Umod:
		return int64(uint64(x) % max(uint64(y), 1)), y != 0
	case And:
		return x & y, true
	case Or:
		return x | y, true
	case Xor:
		return x ^ y, true
	case Shl:
		return x << uint(y), true
	case Shr:
		return int64(uint64(x) >> uint(y)), true
	case Asr:
		return x >> uint(y), true
	case Eq:
		return truth(x == y), true
	case Ne:
		return truth(x != y), true
	case Lt:
		return truth(x < y), true
	case Le:
		return truth(x <= y), true
	case Ult:
		return truth(uint64(x) < uint64(y)), true
	case Ule:
		return truth(uint64(x) <= uint64(y)), true
	}
	return 0, false
}

// Tests says that an instruction gives the result of a comparison.
func (v *Value) Tests() bool { return v.Op >= Eq && v.Op <= In || v.Op >= FLt && v.Op <= FNaN }

// Float says that an instruction gives a float.
func (v *Value) Float() bool { return v.Op >= FAdd && v.Op <= FOf || v.Op == Plain }

// TakesFloats says that all operands of an instruction are floats.
func (v *Value) TakesFloats() bool { return v.Op >= FAdd && v.Op != FOf }

// isTruth says that v is 0 or 1 because it is the result of a test.
func isTruth(v *Value) bool {
	switch v.Op {
	case Const:
		return uint64(v.Imm) < 2
	case And, Or, Xor:
		return isTruth(v.Args[0]) && isTruth(v.Args[1])
	}
	return v.Tests()
}

// halved says that the highest bit of v is never set, as its instruction tells.
func halved(v *Value) bool {
	switch v.Op {
	case Const:
		return v.Imm >= 0
	case Shr:
		return v.Args[1].Op == Const && v.Args[1].Imm&63 != 0
	case And:
		return halved(find(v.Args[0])) || halved(find(v.Args[1]))
	case Load:
		return v.Size > 0 && v.Size < 8
	}
	return v.Tests()
}

// quotient divides a word that may have all 64 bits by a number that is no power of two.
// See Granlund and Montgomery, "Division by Invariant Integers using Multiplication".
func (b *builder) quotient(x *Value, by uint64) *Value {
	if by > 1<<63 { // which goes once at most
		return b.op(Ule, b.num(int64(by)), x)
	}
	if n := bits.TrailingZeros64(by); n > 0 {
		return b.op(Div, b.op(Shr, x, b.num(int64(n))), b.num(int64(by>>n)))
	}
	// The multiplier is 2^(64+l) / by, rounded up, for the l with which it has 65 bits. It
	// gives the quotient of every word. One of half its size does so too if it is even, or
	// if rounding up the half adds little enough.
	l := bits.Len64(by) // 2^(l-1) < by < 2^l
	for s := range l {
		m, rest := bits.Div64(1<<s, 0, by) // below 2^64, as 2^s < by
		if by-rest <= 1<<s {
			return b.op(Shr, b.emit(High, 0, x, b.num(int64(m+1))), b.num(int64(s)))
		}
	}
	m, _ := bits.Div64(1<<l-by, 0, by) // without the highest of the 65 bits
	high := b.emit(High, 0, x, b.num(int64(m+1)))
	half := b.op(Shr, b.op(Sub, x, high), b.num(1)) // so that the sum fits
	return b.op(Shr, b.op(Add, half, high), b.num(int64(l-1)))
}

// op computes a word from two, in the simplest way that gives the same.
func (b *builder) op(op Op, x, y *Value) *Value {
	x, y = find(x), find(y)
	if x.Op == Const && y.Op == Const {
		if n, ok := compute(op, x.Imm, y.Imm); ok {
			return b.num(n)
		}
	}
	switch op {
	case Add, Mul, And, Or, Xor, Eq, Ne:
		if x.Op == Const {
			x, y = y, x
		}
	}
	if op >= Eq && op <= Ule && (y.Op == Const && isByte(x) || x.Op == Const && isByte(y)) {
		// What no byte can be needs no test.
		never, always := true, true
		for i := range int64(256) {
			p, q := x.Imm, y.Imm
			if x.Op != Const {
				p = i
			} else {
				q = i
			}
			r, _ := compute(op, p, q)
			never, always = never && r == 0, always && r == 1
		}
		if never || always {
			return b.num(truth(always))
		}
	}
	switch op {
	case Add:
		switch {
		case isConst(y, 0):
			return x
		case y.Op == Const && x.Op == Add && x.Args[1].Op == Const:
			return b.op(Add, x.Args[0], b.num(x.Args[1].Imm+y.Imm))
		case y.Op == Const && x.Op == Sub && x.Args[1].Op == Const:
			return b.op(Add, x.Args[0], b.num(y.Imm-x.Args[1].Imm))
		case y.Op == Sub && find(y.Args[1]) == x:
			return y.Args[0]
		}
	case Sub:
		p, q, off := x, y, int64(0)
		if p.Op == Add && p.Args[1].Op == Const {
			p, off = find(p.Args[0]), p.Args[1].Imm
		}
		if q.Op == Add && q.Args[1].Op == Const {
			q, off = find(q.Args[0]), off-q.Args[1].Imm
		}
		switch {
		case p == q:
			return b.num(off)
		case y.Op == Const:
			return b.op(Add, x, b.num(-y.Imm))
		case isConst(x, 0):
			return b.emit(Neg, 0, y)
		}
	case Mul:
		if y.Op != Const {
			break
		}
		if n, ok := power(y.Imm); ok {
			return b.op(Shl, x, b.num(n))
		}
		switch y.Imm {
		case 0:
			return y
		case 3, 5, 9:
			n, _ := power(y.Imm - 1)
			return b.emit(AddShl, n, x, x)
		}
		// Words of a prime are often all ones in parts, which shifts make.
		if n, ok := power(-y.Imm); ok {
			return b.emit(Neg, 0, b.op(Shl, x, b.num(n)))
		}
		if n, ok := power(y.Imm + 1); ok {
			return b.op(Sub, b.op(Shl, x, b.num(n)), x)
		}
		if n, _ := power(y.Imm & -y.Imm); n > 0 && y.Imm > 0 {
			return b.op(Shl, b.op(Mul, x, b.num(y.Imm>>n)), b.num(n))
		}
	case Div, Mod:
		if y.Op != Const || y.Imm <= 0 {
			break
		}
		if n, ok := power(y.Imm); ok && op == Div {
			return b.op(Shr, x, b.num(n))
		} else if ok {
			return b.op(And, x, b.num(y.Imm-1))
		}
		// The dividend is below 2^63, so one multiplication gives the
		// quotient exactly: see Granlund and Montgomery, "Division by
		// Invariant Integers using Multiplication".
		l := bits.Len64(uint64(y.Imm - 1))
		m, _ := bits.Div64(1<<(l-1), 0, uint64(y.Imm))
		q := b.op(Shr, b.emit(High, 0, x, b.num(int64(m+1))), b.num(int64(l-1)))
		if op == Div {
			return q
		}
		return b.emit(MulSub, 0, q, y, x)
	case Udiv, Umod:
		if y.Op != Const || y.Imm == 0 {
			break
		}
		if y.Imm == math.MinInt64 { // the highest bit alone, which is a power as well
			if op == Udiv {
				return b.op(Shr, x, b.num(63))
			}
			return b.op(And, x, b.num(math.MaxInt64))
		}
		if _, ok := power(y.Imm); ok || y.Imm > 0 && halved(x) {
			return b.op(map[Op]Op{Udiv: Div, Umod: Mod}[op], x, y)
		}
		q := b.quotient(x, uint64(y.Imm))
		if op == Udiv {
			return q
		}
		return b.emit(MulSub, 0, q, y, x)
	case Asr:
		if isConst(y, 0) {
			return x
		}
	case Shl, Shr:
		if isConst(y, 0) {
			return x
		}
		if y.Op == Const && x.Op == op && x.Args[1].Op == Const {
			if n := x.Args[1].Imm + y.Imm; n < 64 {
				return b.op(op, x.Args[0], b.num(n))
			}
			return b.num(0)
		}
	case And:
		if x == y || isConst(y, -1) || isTruth(x) && isConst(y, 1) {
			return x
		}
		if isConst(y, 0) {
			return y
		}
		if r := b.within(x, y); r != nil {
			return r
		}
	case Or:
		if x == y || isConst(y, 0) {
			return x
		}
		// Outside of a range is not in it.
		if p, q := opposite(x), opposite(y); p != nil && q != nil {
			if r := b.within(p, q); r != nil {
				return b.not(r)
			}
		}
	case Eq, Ne:
		if x == y {
			return b.num(truth(op == Eq))
		}
		if isTruth(x) && y.Op == Const && uint64(y.Imm) < 2 {
			if (y.Imm == 1) == (op == Eq) {
				return x
			}
			return b.not(x)
		}
		if y.Op == Const && x.Op == Add && x.Args[1].Op == Const {
			return b.op(op, x.Args[0], b.num(y.Imm-x.Args[1].Imm))
		}
	case Lt, Le:
		if x == y {
			return b.num(truth(op == Le))
		}
	case Ult:
		if x == y || isConst(y, 0) || isConst(x, -1) {
			return b.num(0)
		}
	case Ule:
		if x == y || isConst(x, 0) || isConst(y, -1) {
			return b.num(1)
		}
	}
	return b.emit(op, 0, x, y)
}

// within turns low <= v and v <= high into one comparison.
func (b *builder) within(x, y *Value) *Value {
	bound := func(c *Value) (v *Value, low, high int64, ok bool) {
		if c.Op != Lt && c.Op != Le {
			return
		}
		strict := truth(c.Op == Lt)
		if c.Args[0].Op == Const {
			return c.Args[1], c.Args[0].Imm + strict, 1<<63 - 1, true
		}
		if c.Args[1].Op == Const {
			return c.Args[0], -1 << 63, c.Args[1].Imm - strict, true
		}
		return
	}
	v, low, high, ok := bound(x)
	w, low2, high2, ok2 := bound(y)
	if !ok || !ok2 || v != w {
		return nil
	}
	low, high = max(low, low2), min(high, high2)
	if low == -1<<63 || high == 1<<63-1 || low > high {
		return nil
	}
	return b.op(Ule, b.op(Sub, v, b.num(low)), b.num(high-low))
}

// opposite gives a comparison that is true when x is not, without adding it to
// the code.
func opposite(x *Value) *Value {
	switch x.Op {
	case Lt:
		return &Value{Op: Le, Args: []*Value{x.Args[1], x.Args[0]}}
	case Le:
		return &Value{Op: Lt, Args: []*Value{x.Args[1], x.Args[0]}}
	}
	return nil
}

func (b *builder) not(x *Value) *Value {
	x = find(x)
	switch x.Op {
	case Const:
		return b.num(x.Imm ^ 1)
	case Eq:
		return b.op(Ne, x.Args[0], x.Args[1])
	case Ne:
		return b.op(Eq, x.Args[0], x.Args[1])
	case Lt:
		return b.op(Le, x.Args[1], x.Args[0])
	case Le:
		return b.op(Lt, x.Args[1], x.Args[0])
	case Ult:
		return b.op(Ule, x.Args[1], x.Args[0])
	case Ule:
		return b.op(Ult, x.Args[1], x.Args[0])
	}
	if x.Op == Xor && isConst(x.Args[1], 1) {
		return x.Args[0]
	}
	return b.op(Xor, x, b.num(1))
}

func (b *builder) load(size int, base *Value, off int64, mem *Value) *Value {
	v := b.emit(Load, off, base)
	v.Size, v.Mem = size, find(mem)
	return v
}

func (b *builder) store(size int, x, base *Value, off int64) *Value {
	v := b.emit(Store, off, x, base)
	v.Size, v.State = size, true
	return v
}
