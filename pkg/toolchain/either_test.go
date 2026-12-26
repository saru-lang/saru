package toolchain

import (
	"strings"
	"testing"
)

const eitherValue = `type Order = Low | High

type Point(x: int, y: int)

fn name(order: Order) -> view Bytes:
    ensure result == ("low" if order is Low else "high")
    return "low" if order is Low else "high"

fn longer(a: Bytes, b: Bytes) -> view Bytes from a, b:
    ensure len(result) >= len(a) and len(result) >= len(b)
    best = a if len(a) >= len(b) else b
    return best

fn far(p: Point) -> int:
    ensure true
    return p.x % 1000 + p.y % 1000

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    for i in range(4):
        out.append(name(Low if i % 2 == 0 else High))
        out.append(s if i > 2 and len(s) < 10 else ",")
        out.push('0' + far(Point(i, 1) if i < 2 else Point(1, i)) % 10)
    if len(out) >= 5:
        head = out[:5].clone()
        out.append(longer(head, s[:3] if len(s) >= 3 else s))
    return out
`

func TestEitherValue(t *testing.T) {
	t.Parallel()
	alike(t, eitherValue, []byte("abcdef"), []byte("low,1high,2low,3highabcdef4low,1"))
	for _, c := range []struct{ code, want string }{
		{"    mut a: Bytes = []\n    a.append(s)\n    b = a if len(s) > 2 else a\n    return b.clone()\n", "values that can be copied"},
		{"    mut a: Bytes = []\n    a.append(s)\n    b = a[0:len(a)] if len(s) > 2 else s\n    a.push('x')\n    return b.clone()\n", "looks into memory that was changed"},
	} {
		r := check(t, map[string]string{"spec.sa": "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "a.sa": "impl f(s: Bytes) -> Bytes:\n" + c.code})
		if len(r.Diagnostics) != 1 || !strings.Contains(r.Diagnostics[0].Message, c.want) {
			t.Errorf("%v, not %q", r.Diagnostics, c.want)
		}
	}
}
