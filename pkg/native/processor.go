// Package native turns optimised programs into machine code. It has all that is
// the same for every processor: which value has which register, the order in
// which things are written, how calls pass their words, and the runtime with its
// heap and threads. A Processor adds how that is said to one of them.
package native

import (
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/macho"
)

// Reg is a register by its number. Numbers mean the same on every processor:
//
//	0 to 14        pass the words of a call and its results, and are free to use
//	15 to 17       hold a value for a moment, such as one that has no register
//	19 to 27, 29   are kept by a function for its caller
//	28             points at the state of the heap
//	30             is where a function returns to, if a call leaves that in a register
//	SP, Zero       are the stack and the number 0
//	Vector and on  hold floats
//
// What a function does to the first kind is known to its callers. Number 18
// belongs to the system. A processor that lacks some of the others gives values
// none of them, but the runtime may name them as if they were there.
type Reg uint32

const (
	Link   Reg = 30
	SP     Reg = 31
	Vector Reg = 32
	Zero   Reg = 64 + 31

	// Scratch is the first of three that hold floats for a moment.
	Scratch = Vector + 13

	none Reg = 255
)

// Regs is a set of registers.
type Regs uint64

func (s Regs) has(r Reg) bool { return s>>r&1 != 0 }

func Set(rs ...Reg) (s Regs) {
	for _, r := range rs {
		s |= 1 << r
	}
	return s
}

// First gives the first n registers, which pass words.
func First(n int) Regs { return Regs(1)<<n - 1 }

// AllVectors are the registers for floats.
const AllVectors = Regs(1<<32-1) << Vector

// Cond is what a comparison found. Two that differ in the lowest bit are
// opposites.
type Cond uint32

const (
	Eq Cond = iota
	Ne
	Hs // the four of numbers without a sign
	Lo
	Mi // for floats, whose comparisons are false when one of the two is NaN
	Pl
	Vs // one of two floats is NaN
	Vc
	Hi
	Ls
	Ge
	Lt
	Gt
	Le
)

// Traits are the numbers in which processors differ.
type Traits struct {
	ir.Limits
	Quick []Reg // the free registers, those to be taken first ahead
	Free  Reg   // the first number behind them
	Kept  []Reg // those that a function keeps for its caller
	// Pushes is how many bytes a call puts on the stack, which is where it
	// returns to, or 0 if that is in the register Link.
	Pushes int
	// Zero says that there is a register with the number 0.
	Zero bool
	// Origin is where the code of a program for Linux begins in memory.
	Origin uint64
	// Extra is how many words the processor wants for itself behind the state
	// of each heap.
	Extra int
	// Past is a register that a call of the system leaves alone.
	Past Reg
	// Restores says that the program itself ends the handler of a signal, with
	// a call of the system.
	Restores bool
	// Negates says that a choice can take the negative of a number for nothing.
	Negates bool
	// spills is Options.Spills.
	spills int
}

// Processor writes the code that differs between processors. The Compiler that
// it belongs to asks it for one piece after another.
type Processor interface {
	Instructions
	Values
	Runtime
}

// Instructions are the steps in which the runtime is written. The first operand
// gets the result, unless said otherwise. None but comparisons and calls of the
// system leave anything that a condition can ask for, and those that follow them
// up to that question do not disturb it: Bcond, Csel and Load.
type Instructions interface {
	Label(name string)
	// Here is the place of the next instruction, and Finish gives the code
	// with the way to turn such a place into a distance from its start.
	Here() int
	Finish() (code []byte, at func(int) int, err error)
	Word(n uint64)            // 8 bytes that are data, ahead of a function
	Bytes(label, data string) // between functions
	// Far loads the address of what Static has a label for.
	Far(d Reg, label string)
	// Settle comes between functions, for processors whose jumps do not reach
	// everywhere, and behind the last one with the size of what follows.
	Settle(size int)
	Align() // comes ahead of a function, for processors that like them in some places
	// Loop comes ahead of a small loop of about n instructions, whose speed would else depend
	// on where it lies: it moves the loop to where that takes no more lines of the cache than
	// it has to. What it adds runs once, when the loop begins, which happens again and again
	// if the loop is in another one.
	Loop(n int, again bool)

	B(to string)
	Bl(to string)
	Blr(r Reg)
	Br(r Reg)
	Bcond(k Cond, to string)
	Cbz(r Reg, to string)
	Cbnz(r Reg, to string)
	Ret()

	Load(d Reg, n uint64)
	Adr(d Reg, label string)
	Mov(d, m Reg)                 // between registers of any kind
	Literal(d Reg, n uint64) bool // a float, if there is a short way to its bits
	Ldr(d, base Reg, slot int)    // of 8 bytes each, as are the next three
	Str(x, base Reg, slot int)
	LdrIndex(d, base, i Reg)
	StrIndex(x, base, i Reg)
	LdrNear(d, base Reg, bytes int) // the 8 bytes at any small distance
	StrNear(x, base Reg, bytes int)
	Ldrb(d, base Reg, bytes int)
	Strb(x, base Reg, bytes int)
	LdrbIndex(d, base, i Reg)

	Add(d, n, m Reg)
	Addi(d, n Reg, imm int)
	AddShift(d, n, m Reg, by int) // n + m << by
	Sub(d, n, m Reg)
	Subi(d, n Reg, imm int)
	SubSP(d, n, m Reg) // where n may be SP
	Mul(d, n, m Reg)
	Madd(d, n, m, s Reg) // s + n*m
	Msub(d, n, m, s Reg) // s - n*m
	Udiv(d, n, m Reg)
	And(d, n, m Reg)
	Andi(d, n Reg, imm uint64)
	Eor(d, n, m Reg)
	Lsl(d, n, m Reg)
	Lsr(d, n, m Reg)
	Lsli(d, n Reg, by int)
	Lsri(d, n Reg, by int)
	Clz(d, n Reg)
	Cmp(n, m Reg)
	Cmpi(n Reg, imm int)
	Cmni(n Reg, imm int) // compares with -imm
	Csel(d, n, m Reg, k Cond)

	// Invoke calls the system by a number, with its arguments in the first
	// registers. The result is in register 0, a failure as minus its number.
	Invoke(number int)
	// Syscall is for the runtime itself. A failure sets Hs and leaves its
	// number in register 0.
	Syscall(what int)
}

// Values is the part that carries out the operations of a program.
type Values interface {
	// Value writes the code of v, unless the Compiler does so itself.
	Value(v *ir.Value)
	// Compare sets the flags for v and gives the condition for its truth.
	Compare(v *ir.Value) Cond
	// Constant says that an operand is part of the instruction.
	Constant(v *ir.Value, at int) bool
	// Harm gives the registers that an instruction changes on its way, apart
	// from those of a call.
	Harm(v *ir.Value) Regs
	// Room is how many bytes of the stack the code for v writes to that are not
	// in the frame, apart from what the runtime sets aside there.
	Room(v *ir.Value) int
	// Beside gives values whose register would be the best one for v too.
	Beside(v *ir.Value) []*ir.Value
	// Floats lists the registers for floats.
	Floats() []Reg

	Adjust(n int) // moves SP by n, which is below 0 for a new frame
	// Keep saves registers in the slots from the one given on, or gives them
	// back.
	Keep(rs []Reg, slot int, back bool)
	// StackLow jumps if SP is below the end of the stack.
	StackLow(to string)
}

// Runtime is the part of the runtime that is best said in the instructions of a
// processor.
type Runtime interface {
	// Begin comes first in the program, when the stack is all there is. Strict makes all operations on floats give one NaN.
	Begin()
	Strict()
	// Pin puts constants back into registers that others may have changed.
	Pin()

	// Skills leaves in a register what the processor can do of what not all
	// can. The program has just started: 19 counts its arguments, and 20 points
	// at them.
	Skills(d Reg)
	// These are functions of the standard library, which say what they do:
	// compress of crypto/sha256, sha1 and sha512, turn24 of
	// crypto/sha3, fold of hash/crc32, crossBlocks, openBlocks and substitute of crypto/aes, addUp of
	// internal/ghash, crossFours and draw of internal/chacha20, and addRow of
	// math/big, or subRow if it takes away.
	Compress()
	Compress1()
	Compress512()
	Turn24()
	FoldSum()
	CrossBlocks()
	OpenBlocks()
	Substitute()
	AddUp()
	CrossFours()
	Draw()
	Row(away bool)

	// Copy moves the bytes that register 2 counts from register 1 to register
	// 0, and changes 0 to 3. Same says in register 0 whether as many bytes at 0
	// and 1 are equal, and changes 0 to 4. Both end with Ret.
	Copy()
	Same()
	// Short leaves in 3 and 4 the 1 to 16 bytes at register 0, of which
	// register 1 says how many there are, and zeros behind them.
	Short()
	// Fold gives the two halves of a product of 128 bits, one xor the other.
	Fold(d, n, m Reg)

	// The atomic steps, all of which every thread sees in one order.
	Observe(d, at Reg)
	Release(x, at Reg)
	// Advance adds n to a word. It gives what was there, and what is there now.
	Advance(old, now, n, at Reg)
	// Exchange puts a word in the place of another, or jumps if that is not
	// the one there.
	Exchange(at, before, after Reg, else_ string)
	// Lock waits until the word is 0, and makes it 1.
	Lock(at Reg)
	// Reserve counts a word up and gives what was there, or jumps if that is
	// the limit already.
	Reserve(d, at, limit Reg, full string)

	// Clock gives the time in nanoseconds in register 0.
	Clock()
	// Interrupted leaves in 3 where the program was when a signal came, and in
	// 4 where the function it was in returns to if that calls no other. What
	// the system says of the program is at register 2.
	Interrupted()
	// Moment says where the registers of a coroutine are then. Floating moves
	// those for floats and vectors between there and the words at register 4,
	// from the one given on: to these words if out, and else back. The result is
	// the word after the last one.
	Moment() Moment
	Floating(at int, out bool) int
	// Library calls a function of the library of macOS, and Ask does so with the
	// arguments of a call in place and gives its result like Invoke.
	Library(name string)
	Ask(name string)
	// Foreign calls a function of another library, given a letter for each
	// argument and the type of the result as in ir.ForeignCall.
	Foreign(what macho.Need, args, result string)
}

// What the runtime asks the system for.
const (
	SysExit = iota
	SysRead
	SysWrite
	SysOpen
	SysMmap
	SysMunmap
	SysFstat
	SysEntropy
	SysSignal
	SysAffinity
	SysClone
	SysLeave
	SysTimer
	SysAltStack
	SysReturn
	SysDup
	SysDirectory
	SysClosing
	SysProgram
	SysThread // what the system calls this thread
	SysTell   // sends one a signal
)

// Float says that a register holds floats.
func (r Reg) Float() bool { return r >= Vector && r < Vector+32 }
