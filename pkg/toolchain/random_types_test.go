package toolchain

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// typesProgram makes up to three types that hold each other, directly, in lists and maps, in a
// Shared, and in types that stand for one of these and store it in a Shared. A Deque and a Heap
// stand for what represents computes. For each it makes values of a few seeds, each in two ways,
// which differ only in the order in which its maps are filled, and compares them all. It gives the
// types and the code.
func typesProgram(r *rand.Rand) (spec, code string) {
	var types, impls, makers, run strings.Builder
	wrapped := map[string]string{}
	of := func(base string) string {
		name := strings.NewReplacer("List[", "ListOf", "Map[int, ", "MapOf", "]", "").Replace(base) + "Kept"
		if wrapped[name] == "" {
			wrapped[name] = base
			spec, code := kept(name, base)
			types.WriteString(spec)
			impls.WriteString(code)
		}
		return name
	}
	n := 1 + r.Intn(3)
	for i := range n {
		var fields, values []string
		var before strings.Builder
		for k := range 1 + r.Intn(2) {
			other := fmt.Sprintf("T%d", r.Intn(n))
			made := func(more int) string {
				return fmt.Sprintf("made%s(deep - 1, seed + %d, back)", other, more)
			}
			list := "[" + made(1) + ", " + made(2) + "]"
			if r.Intn(2) == 0 {
				list = "[" + made(1) + "]"
			}
			kind, value := "int", "seed % 2"
			switch r.Intn(12) {
			case 0:
			case 1:
				kind, value = other, made(1)
			case 2:
				kind, value = "Option["+other+"]", fmt.Sprintf("maybe%d", k)
				fmt.Fprintf(&before, "    mut maybe%d: Option[%s] = None\n    if seed %% 3 > 0:\n        maybe%d = Some(%s)\n", k, other, k, made(1))
			case 3:
				kind, value = "List["+other+"]", list
			case 4:
				kind = of(other)
				value = kind + ".of(" + made(1) + ")"
			case 5:
				kind = of("List[" + other + "]")
				value = kind + ".of(" + list + ")"
			case 6:
				kind, value = "Shared["+other+"]", "Shared.new("+made(1)+")"
			case 7:
				kind, value = "deque.Deque["+other+"]", fmt.Sprintf("ring%d", k)
				fmt.Fprintf(&before, strings.ReplaceAll("    mut RING = deque.Deque[%s].new()\n    if back:\n        for more in range(5):\n            RING.pushBack(made%s(0, more, false))\n        for _ in range(5):\n            _ = RING.popFront()\n    RING.pushBack(%s)\n    RING.pushBack(%s)\n", "RING", value), other, other, made(1), made(2))
			case 8:
				kind, value = "heap.Heap[int]", fmt.Sprintf("heap%d", k)
				before.WriteString(strings.ReplaceAll("    mut HEAP = heap.Heap[int].new()\n    HEAP.push(1 if back else seed)\n    HEAP.push(seed if back else 1)\n    HEAP.push(2)\n", "HEAP", value))
			default:
				kind, value = "Map[int, "+other+"]", fmt.Sprintf("map%d", k)
				fmt.Fprintf(&before, strings.ReplaceAll("    mut MAP: Map[int, %s] = Map.new()\n    MAP.put(1, %s)\n    if back:\n        for more in range(9):\n            MAP.put(100 + more, made%s(0, more, false))\n        for more in range(9):\n            _ = MAP.remove(108 - more)\n    MAP.put(2, %s)\n", "MAP", value), other, made(1), other, made(2))
				if r.Intn(2) == 0 {
					kind = of(kind)
					value = kind + ".of(" + value + ")"
				}
			}
			fields = append(fields, fmt.Sprintf("f%d: %s", k, kind))
			values = append(values, value)
		}
		fmt.Fprintf(&types, "type T%d = End%d(n: int) | More%d(%s) implements Clone\n", i, i, i, strings.Join(fields, ", "))
		fmt.Fprintf(&makers, "fn madeT%d(deep: int, seed: int, back: bool) -> T%d:\n    decreases deep\n    if deep <= 0:\n        return End%d(seed %% 3)\n%s    return More%d(%s)\n\n", i, i, i, before.String(), i, strings.Join(values, ", "))
		fmt.Fprintf(&run, "    all%d = [", i)
		for seed := range 3 {
			deep := 1 + r.Intn(2)
			fmt.Fprintf(&run, "madeT%d(%d, %d, true), madeT%d(%d, %d, false), ", i, deep, seed, i, deep, seed)
		}
		fmt.Fprintf(&run, "madeT%d(0, 1, true)]\n    for left in all%d:\n        again = left.clone()\n        for right in all%d:\n            out.push(1 if again == right else 0)\n            out.push(1 if again != right or hash(again) == hash(right) else 0)\n", i, i, i)
	}
	const uses = "use std::collections::deque\nuse std::collections::heap\n\n"
	return uses + types.String() + "\n", uses + impls.String() + makers.String() + "impl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n" + run.String() + "    return out\n"
}

// Two values of any type are equal in a program where they are for the interpreter, and the
// code for that is made in a short time, whatever a type contains.
func TestRandomTypes(t *testing.T) {
	t.Parallel()
	target := tested(t)
	count, first := 40, 0
	if n, err := strconv.Atoi(os.Getenv("PROGRAMS")); err == nil {
		count = n
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	of, parts, err := partOf(os.Getenv("PART"))
	if err != nil {
		t.Fatal(err)
	}
	long := allowTooLong(t, count/parts)
	for i := of; i < count; i += parts {
		seed := first + i
		t.Run(strconv.Itoa(seed), func(t *testing.T) {
			t.Parallel()
			r := rand.New(rand.NewSource(int64(seed)))
			spec, code := typesProgram(r)
			var without []string
			for _, pass := range ir.Passes {
				if r.Intn(4) == 0 {
					without = append(without, pass)
				}
			}
			wrong, tooMuch := make(chan string, 1), false
			go func() {
				says, ran := unlikeWith(t, filepath.Join(t.TempDir(), "f"), spec+randomSpec, code, nil, false, native.Options{CheckMemory: true, Target: target, Without: without, Spills: spilled(int64(seed))})
				if tooMuch = long.is(says, ran); tooMuch {
					says = ""
				}
				wrong <- says
			}()
			says := "no end after a minute"
			select {
			case says = <-wrong:
			case <-time.After(time.Minute):
			}
			if says != "" {
				t.Fatalf("seed %d, without %v: %s\n%s%s", seed, without, says, spec, code)
			} else if tooMuch {
				t.Skip("more than the interpreter does")
			}
		})
	}
}
