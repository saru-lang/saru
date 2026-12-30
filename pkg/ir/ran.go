package ir

import (
	"bytes"
	"cmp"
	"encoding/binary"
	"fmt"
	"maps"
	"math"
	"math/big"
	"math/bits"
	"slices"
)

// ran runs a function on some words before the first pass and after each one, and compares what
// it does: the functions that it calls and what it gives them, what it leaves in memory that is
// not its own, what it allocates and frees, and its results. The words are no values that the
// program has. So nothing is said of a run that breaks what a proof has shown.
type ran struct {
	is     map[*Value]kind // of the words from elsewhere
	inputs []*input
	area   int64           // bytes of the frame that what it calls is given
	narrow map[asked]int64 // the bits that a word can have
	near   []int64         // what the function compares with
}

type kind uint8

const (
	number kind = iota
	pointer
	truthful
)

// input is what the function finds. A word that nothing asked for before is chosen when it is.
type input struct {
	try    uint64
	near   []int64
	words  map[asked]int64
	memory map[int64]byte
	arenas int64
	first  *run
}

// asked says where a word comes from: a parameter, a result of the n-th call, or the frame
// after it.
type asked struct {
	from Op
	n, k int64
}

type run struct {
	*input
	*ran
	f      *Func
	later  bool
	are    []int64
	made   []bool
	calls  int64
	last   map[*Value]int64
	put    map[int64]byte // in memory that is not its own
	own    []*arena
	gone   map[int64]bool // memory of others that it freed
	steps  int
	been   map[*Block]bool
	did    []event
	out    []piece
	broken string // what a proof would have ruled out
}

type arena struct {
	data  []byte
	set   []bool
	size  int64
	freed bool
	frame bool
}

type event struct {
	name  string
	words []piece
}

// piece is a word, and what its memory begins with if it is the address of some that the
// function made.
type piece struct {
	n     int64
	own   bool
	data  []byte
	set   []bool
	parts map[int]piece
}

const (
	mostSteps   = 20000
	enoughSteps = 12000
	tried       = 96
	apart       = 1 << 32 // between two pieces of memory
	others      = 1 << 44
	mine        = 1 << 45
	enough      = 1 << 40 // elements that memory has room for once it has grown
	unset       = 0x5a5a5a5a5a5a5a5a
	most        = 1 << 22 // bytes
)

// wrong is the panic that ends a run.
type wrong string

func (b *builder) ran() *ran {
	if b.limits.Wrong == nil {
		return nil
	}
	out := &ran{is: map[*Value]kind{}, narrow: map[asked]int64{}}
	for _, x := range b.Blocks {
		for _, v := range x.Values {
			switch v.Op {
			case Machine:
				return nil
			case Call:
				out.area = max(out.area, v.Imm)
			}
		}
	}
	out.kinds(b.Func)
	// Those tries stay that come to a block where no other one was, and others as long as they
	// take little time. The later ones differ in one word from one that stayed.
	been, steps := map[*Block]bool{}, 0
	for try := range uint64(tried) {
		h := mixed(try+1, uint64(len(b.Name)))
		in := &input{try: h, near: out.near, words: map[asked]int64{}, memory: map[int64]byte{}}
		if n := uint64(len(out.inputs)); try >= tried/3 && n > 0 {
			of := out.inputs[h>>8%n]
			for _, i := range [2]uint64{h >> 16 % n, h >> 24 % n} {
				if in := out.inputs[i]; len(in.first.been) > len(of.first.been) {
					of = in
				}
			}
			in.try, in.arenas, in.words = of.try, of.arenas, maps.Clone(of.words)
			in.other(out, h)
		}
		r := out.run(b.Func, in, false)
		if err := r.all(); err != "" || r.broken != "" {
			continue
		}
		some := len(been)
		for x := range r.been {
			been[x] = true
		}
		if len(been) > some || steps+r.steps < enoughSteps {
			steps += r.steps
			in.first = r
			out.inputs = append(out.inputs, in)
		}
	}
	return out
}

// kinds finds the words that are used as addresses, and those that are true or false.
func (n *ran) kinds(f *Func) {
	var mark func(v *Value, k kind)
	mark = func(v *Value, k kind) {
		if v = find(v); n.is[v] != number {
			return
		}
		switch v.Op {
		case Param, Result, Load:
			n.is[v] = k
		case Phi:
			n.is[v] = k
			for _, a := range v.Args {
				mark(a, k)
			}
		case Select:
			n.is[v] = k
			mark(v.Args[1], k)
			mark(v.Args[2], k)
		case Add, AddShl, Sub:
			if k == pointer {
				n.is[v] = k
				mark(v.Args[0], k)
			}
		case And, Or, Xor:
			if k == truthful {
				n.is[v] = k
				mark(v.Args[0], k)
				mark(v.Args[1], k)
			}
		}
	}
	for _, x := range f.Blocks {
		if x.If != nil {
			mark(x.If, truthful)
		}
		for _, v := range x.Values {
			if v.Op >= Eq && v.Op <= Ule {
				for _, a := range v.Args {
					if a = find(a); a.Op == Const && !slices.Contains(n.near, a.Imm) && len(n.near) < 64 {
						n.near = append(n.near, a.Imm)
					}
				}
			}
			switch v.Op {
			case Load, Free, Grow, Digest:
				mark(v.Args[0], pointer)
			case Store:
				mark(v.Args[1], pointer)
			case Copy, Same:
				mark(v.Args[0], pointer)
				mark(v.Args[1], pointer)
			case Select:
				mark(v.Args[0], truthful)
			case Xor:
				if isConst(find(v.Args[1]), 1) {
					mark(v.Args[0], truthful)
				}
			case And, Or:
				for i := range 2 {
					if isTruth(find(v.Args[i])) && find(v.Args[i]).Op != Const {
						mark(v.Args[1-i], truthful)
					}
				}
			}
		}
	}
}

func (n *ran) run(f *Func, in *input, later bool) *run {
	return &run{input: in, ran: n, f: f, later: later, are: make([]int64, f.ids+1), made: make([]bool, f.ids+1),
		last: map[*Value]int64{}, put: map[int64]byte{}, gone: map[int64]bool{}, been: map[*Block]bool{}, own: []*arena{{size: most, frame: true}}}
}

// same compares what the function does now with what it did before the passes.
func (b *builder) same(n *ran, pass string) {
	if n == nil {
		return
	}
	for _, in := range n.inputs {
		r := n.run(b.Func, in, true)
		err := r.all()
		if err == "" {
			err = r.unlike(in.first)
		}
		if err != "" {
			b.limits.Wrong(fmt.Errorf("%s does something else after %s, with words %#x: %s\n%s", b.Name, pass, in.try, err, b.Func))
			n.inputs = nil // the passes behind it say the same
			return
		}
	}
}

func (r *run) all() (err string) {
	defer func() {
		switch w := recover().(type) {
		case nil:
		case wrong:
			err = string(w)
		default:
			panic(w)
		}
	}()
	x, from, edge := r.f.Blocks[0], (*Block)(nil), 0
	for {
		r.been[x] = true
		if from != nil {
			at := -1
			for i, p := range x.Preds {
				if p == from {
					if at = i; edge == 0 {
						break
					}
					edge--
				}
			}
			var now []int64
			for _, p := range x.Phis {
				n := int64(0)
				if !p.State && p.same == nil {
					n = r.of(p.Args[at])
				}
				now = append(now, n)
			}
			for i, p := range x.Phis {
				r.gives(p, now[i])
			}
		}
		for _, v := range x.Values {
			if v.same == nil {
				r.step(v)
			}
		}
		if r.steps += 1 + len(x.Phis); r.steps > mostSteps && !r.later || r.steps > 4*mostSteps {
			panic(wrong("it takes too long"))
		}
		if !r.later {
			r.believe(x)
		}
		if len(x.Succs) == 0 {
			for _, v := range x.Out {
				r.out = append(r.out, r.piece(r.of(v), 3))
			}
			return ""
		}
		from, edge = x, 0
		if x.If != nil && r.of(x.If) == 0 {
			if x = from.Succs[1]; from.Succs[0] == x {
				edge = 1
			}
		} else {
			x = from.Succs[0]
		}
	}
}

func (r *run) gives(v *Value, n int64) { r.are[v.ID], r.made[v.ID] = n, true }

func (r *run) of(v *Value) int64 {
	if v = find(v); !r.made[v.ID] {
		panic(wrong(fmt.Sprintf("v%d is used before it is there", v.ID)))
	}
	return r.are[v.ID]
}

// doubt notes that the words break what a proof has shown.
func (r *run) doubt(why string) {
	if r.broken == "" {
		r.broken = why
	}
}

func (r *run) believe(x *Block) {
	for _, f := range x.facts {
		sum := big.NewInt(f.off)
		for _, t := range f.of {
			if v := find(t.v); !r.made[v.ID] {
				return
			}
			sum.Add(sum, new(big.Int).Mul(big.NewInt(t.n), big.NewInt(r.of(t.v))))
		}
		if sum.Sign() > 0 {
			r.doubt("a fact is not so")
		}
	}
}

// choose gives a word that comes from elsewhere.
func (in *input) choose(k kind, h uint64) int64 {
	switch pick := h >> 32 % 16; {
	case k == pointer:
		in.arenas++
		return others + in.arenas*apart
	case k == truthful:
		return int64(h & 1)
	case pick < 3 && len(in.near) > 0:
		return in.near[h%uint64(len(in.near))] + int64(h>>8%3) - 1
	case pick < 6:
		return int64(h % 4)
	case pick < 10:
		return int64(h % 24)
	case pick < 12:
		return int64(h % 80)
	case pick < 13:
		return int64(' ' + h%90)
	case pick < 15:
		return -int64(h % 1000)
	}
	return int64(mixed(h, 7))
}

// other chooses one word again that is no address.
func (in *input) other(n *ran, h uint64) {
	var all []asked
	for at, word := range in.words {
		if word < others || word >= mine {
			all = append(all, at)
		}
	}
	if len(all) == 0 {
		return
	}
	slices.SortFunc(all, func(x, y asked) int {
		return cmp.Or(cmp.Compare(x.from, y.from), cmp.Compare(x.n, y.n), cmp.Compare(x.k, y.k))
	})
	at := all[h%uint64(len(all))]
	in.words[at] = in.choose(number, mixed(h, 1)) & n.narrow[at]
}

func (r *run) ask(from asked, v *Value) int64 {
	n, known := r.words[from]
	if !known {
		n = r.choose(r.is[v], mixed(r.try, uint64(from.from), uint64(from.n), uint64(from.k)))
		switch {
		case r.is[v] == truthful:
			r.narrow[from] = 1
		case v.Half:
			r.narrow[from] = lowHalf
		default:
			r.narrow[from] = -1
		}
		n &= r.narrow[from]
		r.words[from] = n
	}
	return n
}

// arena gives the memory of the function that an address is in, and where in it.
func (r *run) arena(at int64) (*arena, int64) {
	if at < mine || at >= mine+int64(len(r.own))*apart {
		return nil, 0
	}
	return r.own[(at-mine)/apart], (at - mine) % apart
}

func (r *run) others(at int64) {
	if at < others || at >= mine {
		if r.later {
			panic(wrong(fmt.Sprintf("%#x is no address", at)))
		}
		panic(wrong("no address"))
	}
	if r.gone[at/apart] {
		panic(wrong("freed memory is used"))
	}
}

func (r *run) alloc(size int64) int64 {
	if size < 0 || size > most {
		panic(wrong(fmt.Sprintf("%d bytes are allocated", size)))
	}
	r.own = append(r.own, &arena{size: size})
	return mine + int64(len(r.own)-1)*apart
}

func (a *arena) reach(at, n int64) {
	switch {
	case a.freed:
		panic(wrong("freed memory is used"))
	case at < 0 || at+n > a.size:
		panic(wrong(fmt.Sprintf("%d bytes are used at %d of %d", n, at, a.size)))
	}
	if more := int(at+n) - len(a.data); more > 0 {
		a.data, a.set = append(a.data, make([]byte, more)...), append(a.set, make([]bool, more)...)
	}
}

// read gives a byte, and whether anything was put there.
func (r *run) read(at int64) (byte, bool) {
	if a, i := r.arena(at); a != nil {
		a.reach(i, 1)
		return a.data[i], a.set[i]
	}
	r.others(at)
	if b, ok := r.put[at]; ok {
		return b, true
	}
	b, ok := r.memory[at]
	if !ok {
		b = byte(r.choose(number, mixed(r.try, uint64(at))))
		r.memory[at] = b
	}
	return b, true
}

func (r *run) write(at int64, b byte, set bool) {
	if a, i := r.arena(at); a != nil {
		a.reach(i, 1)
		a.data[i], a.set[i] = b, set
		return
	}
	if r.others(at); set {
		r.put[at] = b
	}
}

func (r *run) load(at int64, size int, k kind) int64 {
	if a, _ := r.arena(at); a == nil {
		r.others(at)
		fresh := true
		for i := range int64(size) {
			_, ok := r.put[at+i]
			_, too := r.memory[at+i]
			fresh = fresh && !ok && !too
		}
		if fresh {
			n := r.choose(k, mixed(r.try, uint64(at)))
			for i := range size {
				r.memory[at+int64(i)] = byte(n >> (8 * i))
			}
		}
	}
	n := uint64(0)
	for i := range size {
		b, set := r.read(at + int64(i))
		if !set {
			b = unset & 255
		}
		n |= uint64(b) << (8 * i)
	}
	return int64(n)
}

func (r *run) store(at int64, size int, n int64) {
	for i := range size {
		r.write(at+int64(i), byte(n>>(8*i)), true)
	}
}

// text puts the bytes of a constant where they are read, and gives their address.
func (r *run) text(v *Value) int64 {
	h := mixed(uint64(v.Op))
	for _, c := range []byte(v.Sym) {
		h = mixed(h, uint64(c))
	}
	at := int64(others + (1<<11+h%(1<<11))*apart)
	if _, there := r.memory[at-1]; there || v.Op == Code {
		return at
	}
	r.memory[at-1] = 0
	data, places := []byte(v.Sym), []int(nil)
	if v.Op == Static {
		data, places = Laid(v.Sym)
	}
	data = slices.Clone(data)
	for _, p := range places {
		binary.LittleEndian.PutUint64(data[p:], binary.LittleEndian.Uint64(data[p:])+uint64(at))
	}
	for i, b := range data {
		r.memory[at+int64(i)] = b
	}
	return at
}

func (r *run) place(v *Value, from int) int64 {
	at := v.Imm + r.of(v.Args[from])
	if len(v.Args) > from+1 {
		at += r.of(v.Args[from+1]) << uint(v.Shift)
	}
	return at
}

func (r *run) count(n int64) int64 {
	if n < 0 || n > most {
		panic(wrong(fmt.Sprintf("a length of %d", n)))
	}
	r.steps += int(n) / 4
	return n
}

// step does what an instruction does.
func (r *run) step(v *Value) {
	r.steps++
	arg := func(i int) int64 { return r.of(v.Args[i]) }
	switch v.Op {
	case Start:
		if !v.State {
			r.gives(v, unset)
		}
		return
	case Param:
		r.gives(v, r.ask(asked{Param, 0, v.Imm}, v))
		return
	case Slot:
		r.gives(v, mine+v.Imm)
		return
	case Data, Static, Code:
		r.gives(v, r.text(v))
		return
	case Seed:
		r.gives(v, r.ask(asked{Seed, 0, v.Imm}, v))
		return
	case Load:
		at := r.place(v, 0)
		if a, i := r.arena(at); a != nil && a.frame && i < r.area && v.Mem != nil && find(v.Mem).Op == Call {
			n := r.ask(asked{Slot, r.last[find(v.Mem)], i}, v)
			if v.Size < 8 {
				n &= 1<<(8*v.Size) - 1
			}
			r.gives(v, n)
			return
		}
		n := r.load(at, v.Size, r.is[v])
		if v.Half {
			n &= lowHalf
		}
		r.gives(v, n)
		return
	case Store:
		r.store(r.place(v, 1), v.Size, arg(0))
		return
	case Call:
		r.calls++
		r.last[v] = r.calls
		r.did = append(r.did, r.event(v))
		return
	case Result:
		r.gives(v, r.result(v))
		return
	case Alloc:
		r.gives(v, r.alloc(arg(0)))
		return
	case Free:
		// Memory for no elements is none, but how large a record is may come from elsewhere.
		if a, _ := r.arena(arg(0)); arg(1) != 0 || a != nil && a.size > 0 {
			r.free(arg(0))
		}
		return
	case Grow:
		r.gives(v, r.grow(arg(0), arg(1), v.Imm))
		return
	case Copy:
		to, from, n := arg(0), arg(1), r.count(arg(2))
		bs, set := make([]byte, n), make([]bool, n)
		for i := range n {
			bs[i], set[i] = r.read(from + i)
		}
		for i := range n {
			r.write(to+i, bs[i], set[i])
		}
		return
	case Same:
		same := true
		for i := range r.count(arg(2)) {
			x, _ := r.read(arg(0) + i)
			y, _ := r.read(arg(1) + i)
			same = same && x == y
		}
		r.gives(v, truth(same))
		return
	case Digest:
		h := mixed(uint64(arg(2)))
		for i := range r.count(arg(1)) {
			x, _ := r.read(arg(0) + i)
			h = mixed(h, uint64(x))
		}
		r.gives(v, int64(h))
		return
	case Fill:
		for i := range r.count(arg(0)) {
			r.store(arg(1)+i*v.Imm, int(v.Imm), arg(2))
		}
		return
	case Scan, Map, Fold, Weave, Mask, Decimal:
		r.wide(v)
		return
	case Repunit:
		n := int64(0)
		for range min(r.count(arg(0)), 16) {
			n = 10*n + 1
		}
		r.gives(v, n)
		return
	}
	if v.State {
		return
	}
	r.gives(v, r.compute(v))
}

func (r *run) compute(v *Value) int64 {
	var in [3]int64
	for i, a := range v.Args {
		if v.Op != Over {
			in[i] = r.of(a)
		}
	}
	x, y := in[0], in[1]
	if !r.later && v.Size == 0 {
		high, low := bits.Mul64(uint64(x), uint64(y))
		switch s := x + y; {
		case v.Op == Add && (x^s)&(y^s) < 0, v.Op == Sub && (x^y)&(x^(x-y)) < 0,
			v.Op == Mul && int64(high)-x>>63&y-y>>63&x != int64(low)>>63,
			v.Op == Shl && (uint64(y) > 63 || x<<uint(y)>>uint(y) != x), (v.Op == Shr || v.Op == Asr) && uint64(y) > 63,
			(v.Op == Div || v.Op == Mod) && x < 0, v.Ranged && y < 0:
			r.doubt("a result does not fit")
		}
	}
	if n, ok := floats(v.Op, x, y, in[2]); ok {
		return n
	}
	n, ok := v.worth(r.of)
	if !ok {
		panic(wrong(fmt.Sprintf("%s has no result for %d and %d", v, x, y)))
	}
	return n
}

// floats computes what the operations on floats give, with one word for every NaN.
func floats(op Op, x, y, z int64) (int64, bool) {
	f := func(n int64) float64 { return math.Float64frombits(uint64(n)) }
	var r float64
	switch op {
	case FAdd:
		r = f(x) + f(y)
	case FSub:
		r = f(x) - f(y)
	case FMul:
		r = f(x) * f(y)
	case FDiv:
		r = f(x) / f(y)
	case FNeg:
		r = -f(x)
	case FAbs:
		r = math.Abs(f(x))
	case FSqrt:
		r = math.Sqrt(f(x))
	case FFloor:
		r = math.Floor(f(x))
	case FCeil:
		r = math.Ceil(f(x))
	case FMA:
		r = math.FMA(f(x), f(y), f(z))
	case FOf:
		r = float64(x)
	case Plain:
		r = f(x)
	case FLt:
		return truth(f(x) < f(y)), true
	case FLe:
		return truth(f(x) <= f(y)), true
	case FNaN:
		return truth(math.IsNaN(f(x))), true
	case Trunc:
		if n := f(x); n > -(1<<63) && n < 1<<63 {
			return int64(n), true
		}
		return 0, true
	default:
		return 0, false
	}
	if math.IsNaN(r) {
		return 0x7ff8000000000000, true
	}
	return int64(math.Float64bits(r)), true
}

func (r *run) result(v *Value) int64 {
	switch of := find(v.Args[0]); of.Op {
	case Call:
		return r.ask(asked{Result, r.last[of], v.Imm}, v)
	case Grow:
		if v.Imm == 1 {
			return enough
		}
		return r.of(of)
	default:
		return r.are[int(r.of(of))+int(v.Imm)]
	}
}

func (r *run) free(at int64) {
	if a, i := r.arena(at); a != nil {
		if a.freed || a.frame || i != 0 {
			panic(wrong("what is freed is no memory"))
		}
		a.freed = true
		return
	}
	r.others(at)
	r.gone[at/apart] = true
}

// grow gives memory of its own a new place. That of others stays where it is, since not every
// run comes to the end of its room.
func (r *run) grow(at, length, size int64) int64 {
	a, i := r.arena(at)
	if a == nil && at >= others {
		r.others(at)
		return at
	}
	to := r.alloc(most)
	if a != nil {
		if a.freed || a.frame || i != 0 {
			panic(wrong("what grows is no memory"))
		}
		n := r.count(length * size)
		b, _ := r.arena(to)
		a.reach(0, n)
		b.data, b.set = slices.Clone(a.data[:n]), slices.Clone(a.set[:n])
		a.freed = true
	}
	return to
}

func (r *run) piece(n int64, depth int) piece {
	a, at := r.arena(n)
	if a == nil {
		return piece{n: n}
	}
	p := piece{n: n, own: true}
	if a.freed || depth == 0 || at >= int64(len(a.data)) {
		return p
	}
	p.data, p.set, p.parts = slices.Clone(a.data[at:]), slices.Clone(a.set[at:]), map[int]piece{}
	for i := 0; i+8 <= len(p.data); i += 8 {
		if n := int64(binary.LittleEndian.Uint64(p.data[i:])); !slices.Contains(p.set[i:i+8], false) {
			if b, _ := r.arena(n); b != nil {
				p.parts[i] = r.piece(n, depth-1)
			}
		}
	}
	return p
}

func (p piece) unlike(q piece) string {
	if p.own != q.own || !p.own && p.n != q.n {
		if p.n == enough || q.n == enough || p.n >= mine && q.n >= mine && p.n < 2*mine && q.n < 2*mine {
			return "" // the room of a list, or a number counted from where some memory is
		}
		return fmt.Sprintf("%#x was %#x", q.n, p.n)
	}
	for i, set := range p.set {
		if part, ok := p.parts[i&^7]; ok {
			other, ok := q.parts[i&^7]
			if !ok {
				if i&^7+8 > len(q.data) {
					return fmt.Sprintf("at %d is nothing", i)
				}
				other.n = int64(binary.LittleEndian.Uint64(q.data[i&^7:]))
			}
			if err := part.unlike(other); err != "" {
				return fmt.Sprintf("at %d: %s", i, err)
			}
			continue
		}
		if set && (i >= len(q.set) || !q.set[i] || p.data[i] != q.data[i]) {
			if word := i &^ 7; word+8 <= min(len(p.data), len(q.data)) {
				if x, y := p.data[word:word+8], q.data[word:word+8]; isEnough(x) || isEnough(y) {
					continue
				}
				return fmt.Sprintf("the bytes at %d are %x and were %x", word, q.data[word:word+8], p.data[word:word+8])
			}
			return fmt.Sprintf("the byte at %d", i)
		}
	}
	return ""
}

func isEnough(b []byte) bool { return bytes.Equal(b, binary.LittleEndian.AppendUint64(nil, enough)) }

// event has what a call gets, and what is given up if it fails.
func (r *run) event(v *Value) event {
	e := event{name: v.Sym}
	for _, a := range v.Given() {
		e.words = append(e.words, r.piece(r.of(a), 3))
	}
	if v.Held == nil {
		return e
	}
	for _, a := range v.Held.Acts {
		var ps []piece
		mine := false
		for i, w := range a.Words {
			p := piece{n: w.N}
			switch w.From {
			case Operand:
				p = r.piece(r.of(v.Args[v.Held.From+w.Of]), 1)
			case Behind:
				p = r.piece(r.load(r.of(v.Args[v.Held.From+w.Of])+w.N, 8, number), 1)
			}
			mine = mine || i == 0 && p.own
			ps = append(ps, p)
		}
		if a.Kind == Discard && mine {
			continue // it may have a place in the frame after homes
		}
		e.name += fmt.Sprintf(", %d %d %d %d %s", a.Kind, a.Phase, a.Size, a.N, a.Sym)
		e.words = append(e.words, ps...)
	}
	return e
}

func (r *run) unlike(first *run) string {
	each := func(ps, qs []piece) string {
		if len(ps) != len(qs) {
			return fmt.Sprintf("%d words were %d", len(qs), len(ps))
		}
		for i := range ps {
			if err := ps[i].unlike(qs[i]); err != "" {
				return fmt.Sprintf("word %d: %s", i, err)
			}
		}
		return ""
	}
	for i, e := range first.did {
		if i >= len(r.did) {
			return fmt.Sprintf("it does not come to call %d, of %q", i+1, e.name)
		}
		if d := r.did[i]; d.name != e.name {
			return fmt.Sprintf("call %d is of %q and was of %q", i+1, d.name, e.name)
		} else if err := each(e.words, d.words); err != "" {
			return fmt.Sprintf("call %d, of %q, %s", i+1, e.name, err)
		}
	}
	if n := len(first.did); len(r.did) > n {
		return fmt.Sprintf("it calls %q too", r.did[n].name)
	}
	if err := each(first.out, r.out); err != "" {
		return "the results: " + err
	}
	if n, m := r.live(), first.live(); n != m {
		return fmt.Sprintf("%d pieces of memory are left and were %d", n, m)
	}
	for at := range first.gone {
		if !r.gone[at] {
			return "it does not free what it got"
		}
	}
	for at := range r.gone {
		if !first.gone[at] {
			return "it frees what it did not"
		}
	}
	return first.unlikePut(r)
}

func (r *run) live() (n int) {
	for _, a := range r.own {
		if !a.freed && !a.frame {
			n++
		}
	}
	return n
}

func (r *run) unlikePut(now *run) string {
	word := func(r *run, at int64) (n int64) {
		for i := range int64(8) {
			b, ok := r.put[at+i]
			if !ok {
				b = r.memory[at+i]
			}
			n |= int64(b) << (8 * i)
		}
		return n
	}
	seen := map[int64]bool{}
	for _, puts := range [2]map[int64]byte{r.put, now.put} {
		for at := range puts {
			if at &^= 7; seen[at] || r.gone[at/apart] {
				continue
			}
			seen[at] = true
			if err := r.piece(word(r, at), 3).unlike(now.piece(word(now, at), 3)); err != "" {
				return fmt.Sprintf("memory at %#x: %s", at, err)
			}
		}
	}
	return ""
}
