package toolchain

import (
	"path/filepath"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// A loop that takes the elements of a list turns the list round first. What the program read or
// wrote there before that is no more what stands there.
func TestElementsThatALoopTakes(t *testing.T) {
	t.Parallel()
	const head = `fn text(n: int) -> bytes:
    mut out: bytes = []
    for i in range(n % 7 + 1 if n > 0 else 1):
        out.push('a' + i)
    return out

type Sub(a: bytes, b: List[bytes], k: int)

type Rec(note: bytes, sub: Sub, n: int)

fn rec(n: int) -> Rec:
    return Rec(text(n), Sub(text(n + 1), [text(n), text(2)], n), n)

fn sizeOf(move given: Rec) -> int:
    b = given.sub.b
    return len(given.note) * 100 + len(given.sub.a) * 10 + len(b)

impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
`
	for name, body := range map[string]string{
		"a loop": `    for at in range(2):
        mut b = [text(at)]
        b.push(text(3))
        for v in move b:
            out.push(len(v))
`,
		"a list made with for": `    for at in range(5):
        mut b = [text(at), text(2)]
        b.push(text(3))
        some = [v for v in move b if len(v) != 3]
        for v in some:
            out.push(len(v))
`,
		"numbers": `    for at in range(3):
        mut b = [at, at + 10]
        b.push(at + 20)
        for v in move b:
            out.push(v)
`,
		"nested lists": `    for at in range(4):
        mut b = [[text(at)], [text(at + 1), text(at + 2)]]
        b.push([text(5)])
        for inner in move b:
            for v in move inner:
                out.push(len(v))
`,
		"records": `    for at in range(4):
        mut b = [rec(at), rec(at + 1)]
        b.push(rec(5))
        for v in move b:
            out.push(sizeOf(v))
`,
		"a field of a record": `    for at in range(4):
        mut whole = rec(at)
        whole.sub.b.push(text(5))
        for v in move whole.sub.b:
            out.push(len(v))
        out.push(whole.n)
`,
		"one that was read before": `    for at in range(4):
        mut b = [text(at), text(2)]
        b.push(text(5))
        first = len(b[0])
        for v in move b:
            out.push(first * 10 + len(v))
`,
		"one that is changed": `    for at in range(4):
        mut b = [text(at), text(2)]
        b[1] = text(4)
        b.push(text(5))
        for v in move b:
            out.push(len(v))
`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			for _, starves := range []bool{false, true} {
				if wrong, ran := unlike(t, filepath.Join(t.TempDir(), "f"), head+body+"    return out\n", nil, starves, native.Options{CheckMemory: true, Target: tested(t), Starve: starves}); wrong != "" || !ran {
					t.Errorf("starves %v: %s", starves, wrong)
				}
			}
		})
	}
}
