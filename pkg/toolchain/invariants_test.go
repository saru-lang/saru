package toolchain

import "testing"

// What a method of spec.sa ensures may count on the invariants of its type, and
// whoever uses that has to have a value for which they hold.
func TestPromisesCountOnInvariants(t *testing.T) {
	t.Parallel()
	const kind = `type T(n: int, xs: Bytes):
    invariant 0 <= self.n
    invariant len(self.xs) == self.n

    fn a(self) -> r: int:
        ensure r >= 0
        return self.n

`
	if r := check(t, map[string]string{"spec.sa": kind + "fn f(xs: Bytes) -> int:\n    ensure result >= 0\n    return T(len(xs), xs).a()\n"}); !r.OK {
		t.Errorf("a value that keeps the invariants: %v", r.Diagnostics)
	}
	if r := check(t, map[string]string{"spec.sa": kind + "fn f(n: int) -> int:\n    ensure result >= 0\n    return T(n, \"\").a()\n"}); r.OK {
		t.Error("a value that breaks the invariants keeps the promise")
	}
}
