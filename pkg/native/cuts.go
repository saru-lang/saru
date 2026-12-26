package native

import "github.com/saru-lang/saru/pkg/ir"

// A coroutine that keeps its processor for long while others wait is cut: its thread
// gets a signal, whose handler writes down all registers and sends the thread
// back to the loop of its worker, as if the coroutine had left. To go on with it, on
// any thread, the worker sends itself the same signal, and the handler puts all
// registers back. So a coroutine pays nothing for this until it is cut.
//
// What belongs to a thread, such as its heap, must not change hands half done.
// Only the scheduler and the runtime work on that. So the code of the functions
// that the scheduler uses comes first in the program and the runtime last, and
// a coroutine is cut only in what lies between.
const (
	cutAt   = 128 // where in the page of a worker the registers are, in words
	cutSize = 128 // and how many words they have there
	cutHead = keptWords + 2
	nudged  = 40 // the word of a worker that says that it is to cut
	named   = 41 // and that with what the system calls its thread
	cut     = 1  // what the loop gets from a coroutine that was cut

	// The labels around the code where that can happen.
	firstOf = "what can be cut"
	endOf   = "what cannot be cut"
)

// Moment says where a handler finds the registers of what it interrupted, in
// words from what Interrupted leaves in register 2.
type Moment struct {
	Result, Program, Thread int // register 0, the place in the program, and register 28
	// Words lists what else belongs to a coroutine, each with its first word
	// and how many there are.
	Words [][2]int
}

func (c *Compiler) sigCut() uint64 {
	if c.Linux {
		return 23
	}
	return 16 // SIGURG on both, which does nothing if nobody handles it
}

// ordered puts the functions that the scheduler uses ahead of the others, and
// says how many they are.
func (c *Compiler) ordered(funcs []*ir.Func) ([]*ir.Func, int) {
	if !c.HasCoroutines {
		return funcs, 0
	}
	used := map[string]bool{}
	var use func(f *ir.Func)
	use = func(f *ir.Func) {
		if f == nil || used[f.Name] {
			return
		}
		used[f.Name] = true
		for _, b := range f.Blocks {
			for _, v := range b.Values {
				if v.Op == ir.Call && v.Sym[0] != '.' {
					use(c.funcs[v.Sym])
				}
			}
		}
	}
	for _, f := range funcs {
		if ir.Schedules(f.Name) {
			use(f)
		}
	}
	var first, others []*ir.Func
	for _, f := range funcs {
		if used[f.Name] {
			first = append(first, f)
		} else {
			others = append(others, f)
		}
	}
	return append(first, others...), len(first)
}

func init() {
	parts[machine+"nudge"] = func(c *Compiler) {
		c.Load(1, 1)
		c.Str(1, 0, nudged)
		c.Ldr(0, 0, named)
		c.Load(1, c.sigCut())
		c.System(SysTell)
	}
	// parted moves the registers of a coroutine from the page of the worker to
	// memory of their own. Ahead of them it leaves what a coroutine has on its
	// stack that has left, so that resume, which knows no difference, goes to
	// revive.
	parts[machine+"parted"] = func(c *Compiler) {
		c.Subi(SP, SP, 16)
		c.Str(Link, SP, 0)
		c.Load(0, 8*(cutHead+cutSize))
		c.Bl("alloc")
		c.Str(0, SP, 1)
		c.Adr(1, "revive")
		c.Str(1, 0, len(c.Kept)) // the register Link
		c.Str(1, 0, keptWords)   // where a processor without one finds that
		c.Ldr(1, 28, HeapSelf)
		c.Addi(1, 1, 8*cutAt)
		c.Addi(0, 0, 8*cutHead)
		c.Load(2, 8*cutSize)
		c.Bl("copy")
		c.Ldr(0, SP, 1)
		c.Ldr(Link, SP, 0)
		c.Addi(SP, SP, 16)
	}
}

// revive goes on with a coroutine that was cut. The stack at hand is what
// parted made, and that of the loop is free. The signal may come a little later
// than the call returns.
func (c *Compiler) revive() {
	c.Label("revive")
	c.Addi(1, SP, 0)
	c.Ldr(16, 28, HeapLoop)
	c.Addi(SP, 16, 0)
	c.Subi(SP, SP, 16)
	c.Subi(1, 1, 8*keptWords+c.Pushes)
	c.Str(1, SP, 0)
	c.Addi(1, 1, 8*cutHead)
	c.Ldr(0, 28, HeapSelf)
	c.Addi(0, 0, 8*cutAt)
	c.Load(2, 8*cutSize)
	c.Bl("copy")
	c.Ldr(0, SP, 0)
	c.Load(1, 8*(cutHead+cutSize))
	c.Bl("free")
	c.Label("reviving")
	c.Ldr(0, 28, HeapSelf)
	c.Ldr(0, 0, named)
	c.Load(1, c.sigCut())
	c.System(SysTell)
	c.Label("revival")
	c.B("revival")
	c.Label("revived")
}

// cutter writes the handler.
func (c *Compiler) cutter() {
	c.revive()
	c.Label("cut")
	c.Interrupted()
	m := c.Moment()
	// between goes on only if the program was between two labels.
	between := func(from, to, no string) {
		c.Adr(5, from)
		c.Cmp(3, 5)
		c.Bcond(Lo, no)
		c.Adr(5, to)
		c.Cmp(3, 5)
		c.Bcond(Hs, no)
	}
	between("reviving", "revived", "no revival")
	c.Ldr(5, 2, m.Thread)
	c.Ldr(4, 5, HeapSelf)
	c.exchange(m, false)
	c.Ret()
	c.Label("no revival")
	between(firstOf, endOf, "no cut")
	c.Ldr(5, 2, m.Thread)
	c.Ldr(4, 5, HeapSelf)
	c.Ldr(3, 4, nudged)
	c.Cbz(3, "no cut")
	c.Str(Zero, 4, nudged)
	c.exchange(m, true)
	c.Adr(3, "back to the loop")
	c.Str(3, 2, m.Program)
	c.Load(3, cut)
	c.Str(3, 2, m.Result)
	c.Label("no cut")
	c.Ret()
}

// exchange moves the registers of a coroutine to the page of the worker at
// register 4 if out, and else from there. The state of the heap is at 5.
func (c *Compiler) exchange(m Moment, out bool) {
	c.Addi(4, 4, 8*cutAt)
	at := 0
	some := func(base Reg, words [2]int) {
		for i := range words[1] {
			if out {
				c.Ldr(3, base, words[0]+i)
				c.Str(3, 4, at)
			} else {
				c.Ldr(3, 4, at)
				c.Str(3, base, words[0]+i)
			}
			at++
		}
	}
	for _, w := range m.Words {
		some(2, w)
	}
	some(5, [2]int{HeapStack, 1})
	some(5, [2]int{c.ExtraAt(), c.Extra})
	at = c.Floating(at, out)
	if at > cutSize {
		panic("a coroutine has more registers than there is room for")
	}
}
