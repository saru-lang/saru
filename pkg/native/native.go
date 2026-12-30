package native

import (
	"fmt"
	"runtime"
	"slices"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/macho"
)

// Compiler writes a program with the help of a Processor.
type Compiler struct {
	Processor
	*Traits
	Linux bool // rather than macOS
	Tidy  bool // the program checks its memory

	funcs map[string]*ir.Func
	// harms says which registers a function may change, once its code exists.
	harms map[string]Regs
	busy  map[string]bool
	texts map[string]string
	order []string
	names int // that Unique gave
	// statics has the constants that hold places of their own.
	statics []string
	// HasCoroutines says that the program has coroutines, and room how much of
	// the stack each function needs.
	HasCoroutines bool
	room          map[string]int
	profiled      bool
	copies        bool // counted
	heeds         bool // it watches signals
	guarded       bool // it has coroutines that may fail alone
	starves       bool // it may be told to have no memory
	Demanding     bool // no processor is new enough for it
	ledger        ledger
	Needs         []macho.Need // the functions of libraries that the code calls
	marks         []Mark

	*allocation
	frame int // bytes in the frame ahead of the saved registers
	saved []Reg
	where string
	late  []func() // code that goes behind the function
}

// Options say what a program is made for.
type Options struct {
	CheckMemory bool        // overwrite freed memory and fail on a leak
	Profile     bool        // write down where the program is, a thousand times a second
	Copies      bool        // count the copies of what a share has
	Target      string      // the system and the processor
	Without     []string    // the ir.Passes to leave out
	Starve      bool        // have an allocation of coroutines fail, the next time after one more, and so on
	Held        *Held       // for tests: gets what each call holds, besides the table in the program
	Trial       ir.Trial    // for tests
	Demanding   bool        // for tests: on x86-64, ask for a processor that does not exist
	Wrong       func(error) // for tests: ir.Limits.Wrong
	Spills      int         // for tests: every so manieth value gets no register, all with 1
}

// Image is a program before it becomes a file.
type Image struct {
	Code  []byte
	Needs []macho.Need // the functions of libraries that the code calls
	// Data follows the addresses of these functions on macOS, and Places says which
	// words of it count from its start and have to become addresses.
	Data   []byte
	Places []int
	Marks  []Mark // in the order of the code
	// Copies has the places that may copy what a share has, as Options.Copies counts them.
	Copies []ir.Place
}

// Mark says what the code is for from At on, up to the next mark. A part of the
// runtime has a name but no position.
type Mark struct {
	At int
	ir.Place
}

// runtimeSize is more than the runtime needs in bytes.
const runtimeSize = 1 << 15

// Program compiles the code that runs a fn as a command: it reads the
// arguments, checks the precondition, calls the fn and prints the result.
func Program(prog *core.Program, entry *core.Fn, o Options, traits *Traits, processor func(*Compiler, []*ir.Func) Processor) (*Image, error) {
	// What a function is made of takes far more memory before it is optimized, so
	// no more of them are made than are optimized at once.
	var wg sync.WaitGroup
	turns := make(chan bool, runtime.GOMAXPROCS(0))
	limits := traits.Limits
	if o.Spills > 0 {
		of := *traits
		of.spills = o.Spills
		traits = &of
	}
	limits.Without, limits.Wrong = o.Without, o.Wrong
	copies := &ir.Copies{Counted: o.Copies}
	funcs, err := ir.Compile(prog, entry, o.CheckMemory, o.Target, o.Trial, copies, func(f *ir.Func) {
		turns <- true
		wg.Go(func() {
			ir.Optimize(f, limits)
			<-turns
		})
	})
	wg.Wait()
	if err != nil {
		return nil, err
	}
	c := &Compiler{
		Traits: traits,
		Linux:  o.Target != core.MacOS, Tidy: o.CheckMemory, profiled: o.Profile, copies: o.Copies, funcs: map[string]*ir.Func{},
		harms: map[string]Regs{}, busy: map[string]bool{}, room: map[string]int{}, texts: map[string]string{},
	}
	for _, f := range funcs {
		c.funcs[f.Name] = f
	}
	c.heeds = c.uses(setSignals)
	c.HasCoroutines = c.funcs["~coroutines.begin"] != nil
	c.guarded, c.starves, c.ledger.held = c.funcs[mourns] != nil, o.Starve, o.Held
	c.Demanding = o.Demanding
	for _, sym := range []string{deep, ".fail", ".again"} {
		c.harms[sym] = 0
	}
	c.Processor = processor(c, funcs)
	c.start()
	funcs, inner := c.ordered(funcs)
	for i, f := range funcs {
		if c.HasCoroutines && i == inner {
			c.Label(firstOf)
		}
		c.function(f)
	}
	if c.HasCoroutines {
		c.Label(endOf)
	}
	c.Settle(runtimeSize + c.dataSize())
	c.runtime()
	c.Settle(c.dataSize()) // the runtime looks for texts as well
	for _, s := range c.order {
		c.written(s)
	}
	c.sites()
	laid := c.lay()
	code, at, err := c.Finish()
	if err != nil {
		return nil, err
	}
	c.ledger.settle(code, at)
	data, places := c.place(code, at, laid)
	for i := range c.marks {
		c.marks[i].At = at(c.marks[i].At)
	}
	return &Image{code, c.Needs, data, places, c.marks, copies.Places}, nil
}

// dataSize is how many bytes follow the code, but for the table of the calls that fail.
func (c *Compiler) dataSize() int {
	size := 0
	for _, s := range c.order {
		size += len(s)
	}
	if c.Linux {
		for _, s := range c.statics {
			size += len(s) + 32
		}
	}
	return size
}

// Unique makes a name for a label.
func (c *Compiler) Unique(s string) string {
	c.names++
	return fmt.Sprintf(".%s%d", s, c.names)
}

// Data gives the label of bytes that lie in the program.
func (c *Compiler) Data(s string) string {
	name, ok := c.texts[s]
	if !ok {
		name = fmt.Sprintf("text %d", len(c.texts))
		c.texts[s] = name
		c.order = append(c.order, s)
	}
	return name
}

// Text gives the bytes that have a label.
func (c *Compiler) Text(label string) (string, bool) {
	var n int
	if _, err := fmt.Sscanf(label, "text %d", &n); err != nil {
		return "", false
	}
	return c.order[n], true
}

// After has code written behind that of the function.
func (c *Compiler) After(run func()) {
	place := c.marks[len(c.marks)-1].Place
	c.late = append(c.late, func() { c.mark(place); run() })
}

// TheSystem marks a system call. A sample in one is taken where the call
// returns to, which is where the next mark begins.
const TheSystem = "the system"

// System makes a system call, and marks it in a program that is made for a profile.
func (c *Compiler) System(n int) {
	if !c.profiled || len(c.marks) == 0 {
		c.Processor.Syscall(n)
		return
	}
	was := c.marks[len(c.marks)-1].Place
	c.mark(ir.Place{Fn: TheSystem})
	c.Processor.Syscall(n)
	c.mark(was)
}

// mark says what the code that follows is for.
func (c *Compiler) mark(p ir.Place) {
	if n := len(c.marks); n == 0 || c.marks[n-1].Place != p {
		c.marks = append(c.marks, Mark{c.Here(), p})
	}
}

// looked ends the label behind the look at the stack that a function begins with. One that
// has looked itself and jumps to it there has the same stack again.
const looked = " looked"

func looks(f *ir.Func) bool { return f != nil && f.Deep && !watches(f) }

// function writes the code of f after that of the functions it calls, so that
// it knows which registers they leave alone.
func (c *Compiler) function(f *ir.Func) {
	if c.busy[f.Name] {
		return
	}
	c.busy[f.Name] = true
	harms := Regs(0)
	for _, b := range f.Blocks {
		for _, v := range b.Values {
			if v.Op == ir.Call && v.Sym[0] != '.' {
				c.function(c.funcs[v.Sym])
			}
		}
	}
	anything := Set(c.Quick...) | AllVectors
	known := func(sym string) Regs {
		if h, ok := c.harms[sym]; ok {
			return h
		}
		return anything
	}
	c.allocation = allocate(f, known, c.Processor, c.Traits)
	area := f.Area
	for _, b := range f.Blocks {
		for _, v := range b.Values {
			harms |= c.harm(v, known)
			if v.Op == ir.Call {
				area = max(area, v.Imm)
				harms |= First(len(c.results[v]))
			}
		}
		harms |= First(len(b.Out))
	}
	c.harms[f.Name] = (harms | c.used | First(f.Params)) & anything
	c.saved = nil
	for _, r := range c.Kept {
		if c.used.has(r) {
			c.saved = append(c.saved, r)
		}
	}
	if !c.leaf && c.Pushes == 0 {
		c.saved = append(c.saved, Link)
	}
	c.frame = int(area) + 8*c.slots
	c.where = "fn " + f.Name
	c.Align()
	if c.HasCoroutines {
		need := c.need(f)
		c.room[f.Name] = need
		if f.Coroutine {
			if c.Tidy && need != unknown {
				need += 16 // for the mark that guard leaves
			}
			// The scheduler reads this ahead of the code.
			c.Word(uint64(uint32(need % unknown)))
		}
	}
	c.Label(c.where)
	c.enters(f)
	c.mark(ir.Place{Fn: f.Name})
	if looks(f) {
		low := c.Unique("low")
		c.StackLow(low)
		c.After(func() {
			c.Label(low)
			c.ranOutHere()
		})
		c.Label(c.where + looked)
	}
	c.Adjust(-c.size())
	c.Keep(c.saved, (c.frame+7)/8, false)
	var in []move
	for _, v := range f.Blocks[0].Values {
		if l := c.lives[v.ID]; v.Op == ir.Param && l != nil {
			in = append(in, move{to: l, from: Reg(v.Imm)})
		}
	}
	c.moves(in)
	// Blocks without instructions are passed over by the jumps to them.
	order := slices.DeleteFunc(slices.Clone(f.Blocks), func(b *ir.Block) bool { return b != f.Blocks[0] && c.empty(b) })
	// What is seldom reached comes behind the others, so nothing jumps over it.
	seldom := func(b *ir.Block) bool { return b.Cold && b != f.Blocks[0] }
	order = slices.Concat(slices.DeleteFunc(slices.Clone(order), seldom), slices.DeleteFunc(slices.Clone(order), func(b *ir.Block) bool { return !seldom(b) }))
	for i, b := range order {
		if b.Tight > 0 {
			c.Loop(b.Tight, b.Depth > 1)
		}
		c.Label(c.at(b))
		var next *ir.Block
		if i+1 < len(order) {
			next = order[i+1]
		}
		jump := tail(f, b)
		for _, v := range b.Values {
			if v != jump {
				c.value(v)
			}
		}
		c.end(b, next, jump)
	}
	for i := 0; i < len(c.late); i++ {
		c.late[i]() // which may add more
	}
	c.late = nil
	c.Settle(0)
}

// Listing shows the code of a program before it becomes instructions.
func Listing(prog *core.Program, entry *core.Fn, limits ir.Limits) (string, error) {
	funcs, err := ir.Compile(prog, entry, false, core.MacOS, ir.Trial{}, &ir.Copies{}, func(f *ir.Func) { ir.Optimize(f, limits) })
	out := ""
	for _, f := range funcs {
		out += f.String() + "\n"
	}
	return out, err
}
