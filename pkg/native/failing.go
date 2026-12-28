package native

import (
	"encoding/binary"
	"slices"

	"github.com/saru-lang/saru/pkg/ir"
)

// A coroutine that has no memory or no room on the stack ends alone. Its thread
// writes down the registers and goes back to the loop of its worker, which has
// another coroutine mourn it: std/internal/coroutines/mourn.sa looks at the
// frames on its stack, one after another, and finds in a table what each function
// held. The table says so by the place that a call returns to.
const (
	mourns = "~coroutines.mourn"
	deep   = ".deep" // looks whether there is room on the stack
	failed = 2       // what the loop gets from a coroutine that failed

	// What the end of a stack says besides, see coroutines.sa.
	failsAlone = 2
	mourning   = 8

	growsSome = "some grown"
	growsAll  = "all grown"
)

// ledger is the table before it is written: words, some of which are places in
// the code.
type ledger struct {
	functions, sites []entry
	info             []uint64
	links            []int          // the words of info that are links
	known            map[string]int // what is in info already
	linked           map[uint64]int // which links are there
	starts           map[string]int // where functions are
	texts            []spot
	calls            []call
	words            []spot
	end, size        int // where the table ends, and its bytes
	held             *Held
	heldPlaces       []heldPlace
}

// Held is what a program holds during its calls, as it was before it went into the table,
// which begins at Table in the code. The calls are in the order of the code.
type Held struct {
	Table int
	Calls []HeldCall
}

// HeldCall is a call that returns to At, with the words of all its steps in order.
type HeldCall struct {
	At    int
	Steps [][]uint64
}

// heldPlace is a word of Held that will be where a function or a text is.
type heldPlace struct {
	word *uint64
	to   string
	at   spot
}

// entry is a place in the code, and where in info it is described.
type entry struct{ here, info int }

// spot is a word that will be the place so many bytes ahead of here.
type spot struct{ word, here, back int }

// call is a word that will be where a function is.
type call struct {
	word int
	to   string
}

func watches(f *ir.Func) bool {
	for _, b := range f.Blocks {
		if slices.ContainsFunc(b.Values, func(v *ir.Value) bool { return v.Op == ir.Call && v.Sym == deep }) {
			return true
		}
	}
	return false
}

// enters notes how the frame of f is laid out: its size, what it is, and the
// registers that it keeps with their slots.
func (c *Compiler) enters(f *ir.Func) {
	if !c.guarded {
		return
	}
	kind := uint64(0)
	if f.Coroutine {
		kind = 1
	} else if f.Name == mourns {
		kind = 2
	}
	info := []uint64{uint64(c.size()), kind, uint64(len(c.saved))}
	for i, r := range c.saved {
		info = append(info, uint64(r)|uint64((c.frame+7)/8+i)<<8)
	}
	l := &c.ledger
	if l.starts == nil {
		l.starts, l.known, l.linked = map[string]int{}, map[string]int{}, map[uint64]int{}
	}
	here := c.Here()
	l.starts[f.Name] = here
	l.functions = append(l.functions, entry{here, l.describe(info, nil)})
}

// describe adds words to info, unless they are there. Some are to be the places
// of functions or of texts.
func (l *ledger) describe(info []uint64, calls []call) int {
	key := binary.LittleEndian.AppendUint64(make([]byte, 0, 8*len(info)+8+48*len(calls)), uint64(len(info)))
	for _, w := range info {
		key = binary.LittleEndian.AppendUint64(key, w)
	}
	for _, k := range calls {
		key = binary.LittleEndian.AppendUint64(key, uint64(k.word))
		key = binary.LittleEndian.AppendUint64(key, uint64(len(k.to)))
		key = append(key, k.to...)
	}
	if at, ok := l.known[string(key)]; ok {
		return at
	}
	at := len(l.info)
	l.known[string(key)] = at
	l.info = append(l.info, info...)
	for _, k := range calls {
		l.calls = append(l.calls, call{at + k.word, k.to})
	}
	return at
}

// nothing is the link behind the last step. No link is at word 0 of the table.
const nothing = -1

// link adds a word that says where a step is described, and where the link to the next
// one is. Calls near each other hold much the same, so most lists end like another one,
// and together they take a tenth of what they would if each were written out.
func (l *ledger) link(step, next int) int {
	word := uint64(step) | uint64(next+1)<<32
	at, ok := l.linked[word]
	if !ok {
		at = len(l.info)
		l.linked[word] = at
		l.links = append(l.links, at)
		l.info = append(l.info, word)
	}
	return at
}

// The forms of a word in the table. The rest of it is a number.
const (
	formNumber   = iota // itself
	formRegister        // the register with it
	formSlot            // the slot of the frame
	formFrame           // the address so many bytes above the stack
	formGiven           // what the called function gave
	formPlace           // the next word is a place in the code
	formWide            // the next word is the number
)

// site says what the function holds during the call that was written last.
func (c *Compiler) site(v *ir.Value) {
	if !c.guarded || v.Held == nil {
		return
	}
	var info []uint64
	var calls []call
	add := func(form int, n int64) { info = append(info, uint64(form)|uint64(n)<<3) }
	number := func(n int64) {
		if n >= 0 && n < 1<<58 {
			add(formNumber, n)
		} else {
			add(formWide, 0)
			info = append(info, uint64(n))
		}
	}
	place := func(to string) {
		calls = append(calls, call{len(info), to})
		info = append(info, 0)
	}
	steps := make([]int, len(v.Held.Acts))
	var full [][]uint64
	for i, a := range v.Held.Acts {
		info, calls = nil, nil
		info = append(info, uint64(a.Kind)|uint64(a.Phase)<<3|uint64(a.Size)<<5|uint64(len(a.Words))<<12|uint64(a.N)<<24)
		if a.Kind == ir.Release {
			place("fn " + a.Sym)
		}
		for _, w := range a.Words {
			switch w.From {
			case ir.Literal:
				number(w.N)
				continue
			case ir.Given:
				add(formGiven, w.N)
				continue
			}
			x := v.Args[v.Held.From+w.Of]
			if w.From == ir.Behind {
				add(formSlot, (x.Imm+w.N)/8)
				continue
			}
			switch x.Op {
			case ir.Const:
				number(x.Imm)
				continue
			case ir.Slot:
				add(formFrame, x.Imm)
				continue
			case ir.Data:
				add(formPlace, 0)
				place(c.Data(x.Sym))
				continue
			case ir.Code:
				add(formPlace, 0)
				place("fn " + x.Sym)
				continue
			}
			l := c.lives[x.ID]
			if l != nil {
				l = l.root()
			}
			switch {
			case l != nil && l.reg != none:
				add(formRegister, int64(l.reg))
			case l != nil && l.slot >= 0:
				add(formSlot, int64(c.slotAt(l)))
			default:
				panic("nobody knows where " + x.String() + " is")
			}
		}
		steps[i] = c.ledger.describe(info, calls)
		if c.ledger.held != nil {
			words := slices.Clone(info)
			for _, k := range calls {
				c.ledger.heldPlaces = append(c.ledger.heldPlaces, heldPlace{word: &words[k.word], to: k.to})
			}
			full = append(full, words)
		}
	}
	if h := c.ledger.held; h != nil {
		h.Calls = append(h.Calls, HeldCall{c.Here(), full})
	}
	list := nothing
	for _, s := range slices.Backward(steps) {
		list = c.ledger.link(s, list)
	}
	c.ledger.sites = append(c.ledger.sites, entry{c.Here(), list})
}

// deep ends the coroutine if there is no room on the stack.
func (c *Compiler) deep(v *ir.Value) {
	low := c.Unique("low")
	c.StackLow(low)
	c.After(func() {
		alone := c.Unique("alone")
		c.Label(low)
		c.Ldr(16, 28, HeapStack)
		c.Andi(16, 16, failsAlone)
		c.Cbnz(16, alone)
		c.ranOutHere()
		c.Label(alone)
		c.Bl("no room")
		c.site(v)
	})
}

// sites writes the table: how many functions and sites there are and where it is
// in the code, then each function with the place where info describes it, each site with
// that of its first link or 0, and then info.
func (c *Compiler) sites() {
	if !c.guarded {
		return
	}
	l := &c.ledger
	// What lies ahead must not have to look beyond the table.
	c.Settle(1 << 30)
	c.Label("sites at")
	c.Adr(0, "sites")
	c.Ret()
	words := []uint64{uint64(len(l.functions)), uint64(len(l.sites)), 0}
	first := len(words) + 2*len(l.functions) + 2*len(l.sites)
	for _, es := range [][]entry{l.functions, l.sites} {
		for _, e := range es {
			l.words = append(l.words, spot{len(words), e.here, 0})
			about := uint64(first + e.info)
			if e.info == nothing {
				about = 0
			}
			words = append(words, 0, about)
		}
	}
	for _, at := range l.links {
		word := l.info[at] + uint64(first)
		if word>>32 > 0 {
			word += uint64(first-1) << 32
		}
		l.info[at] = word
	}
	words = append(words, l.info...)
	texts := map[string]spot{}
	for i, s := range c.order {
		texts[c.texts[s]] = l.texts[i]
	}
	placeOf := func(to string) spot {
		s, ok := texts[to]
		if !ok {
			s.here = l.starts[to[len("fn "):]]
		}
		return s
	}
	for i, p := range l.heldPlaces {
		l.heldPlaces[i].at = placeOf(p.to)
	}
	for _, k := range l.calls {
		s := placeOf(k.to)
		s.word = first + k.word
		l.words = append(l.words, s)
	}
	data := make([]byte, 0, 8*len(words))
	for _, w := range words {
		data = binary.LittleEndian.AppendUint64(data, w)
	}
	c.Bytes("sites", string(data))
	l.end, l.size = c.Here(), len(data)
}

// settle writes the places into the table once they are known.
func (l *ledger) settle(code []byte, at func(int) int) {
	if l.size == 0 {
		return
	}
	table := at(l.end) - l.size
	put := func(word, n int) { binary.LittleEndian.PutUint64(code[table+8*word:], uint64(n)) }
	put(2, table)
	for _, s := range l.words {
		put(s.word, at(s.here)-s.back)
	}
	if l.held != nil {
		l.held.Table = table
		for i := range l.held.Calls {
			l.held.Calls[i].At = at(l.held.Calls[i].At)
		}
		for _, p := range l.heldPlaces {
			*p.word = uint64(at(p.at.here) - p.at.back)
		}
	}
}

// written writes bytes that the program has, and notes where they are.
func (c *Compiler) written(s string) {
	name := c.texts[s]
	for c.guarded && len(s)%4 != 0 {
		s += "\x00" // so that they end where they seem to
	}
	c.Bytes(name, s)
	c.ledger.texts = append(c.ledger.texts, spot{0, c.Here(), len(s)})
}

// refused comes where alloc has no memory, when all is again as it was called. If
// grow did so, that has something to undo too.
func (c *Compiler) refused() {
	if !c.guarded {
		c.B("no memory")
		return
	}
	c.Label("refused")
	if c.Pushes > 0 {
		c.Ldr(16, SP, 0)
	} else {
		c.Mov(16, Link)
	}
	for _, from := range []string{growsSome, growsAll} {
		next := c.Unique("next")
		c.Adr(17, from)
		c.Cmp(16, 17)
		c.Bcond(Ne, next)
		c.Addi(SP, SP, c.Pushes)
		if from == growsSome {
			c.Ldr(Link, SP, 0)
			c.Addi(SP, SP, 16)
		} else {
			c.loadAll()
		}
		c.Label(next)
	}
	c.B("starved")
}

// starve has the first allocation fail that a coroutine asks for, then the
// second one after that, then the third, and so on.
func (c *Compiler) starve() {
	if !c.starves || !c.guarded {
		return
	}
	fed := c.Unique("fed")
	c.Ldr(16, 28, HeapStack)
	c.Andi(16, 16, failsAlone)
	c.Cbz(16, fed)
	c.Ldr(16, 28, heapPool)
	c.Addi(16, 16, 8*poolFed)
	c.Mov(17, 11) // which Advance may change
	c.Load(3, 1)
	c.Advance(1, 2, 3, 16)
	c.Mov(11, 17)
	c.Ldr(2, 16, 1)
	c.Cmp(1, 2)
	c.Bcond(Ne, fed)
	c.Addi(2, 2, 1)
	c.Str(2, 16, 1)
	c.Load(2, 0)
	c.Str(2, 16, 0)
	c.B("refused")
	c.Label(fed)
}

// fail ends the coroutine at hand, or the program if that is not in a coroutine.
// All is as when the program called the runtime, or began a function. A coroutine
// that fails with the one it waited for has the size in the record of that one in
// x0, which says what was missing.
func (c *Compiler) fail() {
	c.Label("no room")
	c.Load(16, ExitNoStack)
	c.B("fails")
	c.Label("again") // a coroutine that mourns goes on
	c.Ldr(16, 28, HeapStack)
	c.Andi(16, 16, mourning)
	c.Cbz(16, "fail")
	c.Ret()
	c.Label("fail")
	c.Lsri(16, 0, 1)
	c.Andi(16, 16, 1)
	c.Addi(16, 16, ExitNoMemory)
	c.B("fails")
	c.Label("starved")
	c.Load(16, ExitNoMemory)
	c.Label("fails")
	c.Ldr(17, 28, HeapStack)
	c.Andi(17, 17, failsAlone)
	c.Cbz(17, "ends all")
	c.Ldr(17, 28, HeapLoop)
	c.Cbz(17, "ends all")
	c.Ldr(17, 28, HeapSelf)
	c.Str(16, 17, cutAt+17) // why
	for _, r := range slices.Concat(c.Quick, c.Kept) {
		c.Str(r, 17, cutAt+int(r))
	}
	for _, r := range c.Floats() {
		c.Str(r, 17, cutAt+int(r))
	}
	c.Ldr(16, 28, HeapStack)
	c.Str(16, 17, cutAt+28)
	if c.Pushes > 0 {
		c.Ldr(16, SP, 0)
		c.Str(16, 17, cutAt+int(Link))
	} else {
		c.Str(Link, 17, cutAt+int(Link))
	}
	c.Addi(16, SP, c.Pushes)
	c.Str(16, 17, cutAt+int(SP))
	c.Load(0, failed)
	c.B("back to the loop")
	c.Label("ends all")
	c.Cmpi(16, ExitNoStack)
	c.Bcond(Eq, "no stack somewhere")
	c.B("no memory")
}

func init() {
	parts[machine+"table"] = func(c *Compiler) { c.B("sites at") }
	parts[machine+"mourner"] = func(c *Compiler) { c.Adr(0, "fn "+mourns) }
	// call has its words in memory, and takes as many as a call can have.
	parts[machine+"call"] = func(c *Compiler) {
		c.Mov(14, 0)
		c.Mov(15, 1)
		for r := range Reg(ir.Registers - 1) {
			c.Ldr(r, 15, int(r))
		}
		c.Br(14)
	}
	parts[machine+"spill"] = func(c *Compiler) {
		c.Label("spill more")
		c.Strb(1, 0, 0)
		c.Lsri(1, 1, 8)
		c.Addi(0, 0, 1)
		c.Subi(2, 2, 1)
		c.Cbnz(2, "spill more")
	}
	parts[machine+"discard"] = func(c *Compiler) {
		c.Mul(1, 1, 2)
		c.B("free")
	}
}
