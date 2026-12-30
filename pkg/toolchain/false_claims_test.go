package toolchain

import (
	"strings"
	"testing"
)

// Each of these programs was once accepted, or is next to one that was. The claim marked with ~ is
// false, and the program is right with what stands behind the ~ in its place.
var falseClaims = map[string]string{
	"a variable of a proof that an if in a loop changes": `fn f() -> int:
    ensure result == 0
    proof:
        mut seen: int = 0
    for i in range(3):
        invariant i >= 1 implies seen == 5
        proof:
            if i == 0:
                seen = 5
    proof:
        assert seen == 0 ~ seen == 5
    return 0
`,
	"one that both sides of an if change": `fn f(isNew: bool) -> int:
    ensure result == 0
    proof:
        mut seen: int = 0
    for i in range(3):
        invariant i == 0 or seen == 5
        proof:
            if isNew and i > 7:
                pass
            elif i < 3:
                seen = 5
            else:
                seen = 6
    proof:
        assert seen == 0 ~ seen == 5
    return 0
`,
	"one that a match in a loop changes": `fn f(given: Option[int]) -> int:
    ensure result == 0
    proof:
        mut seen: int = 0
    for i in range(3):
        invariant i >= 1 implies seen == 5
        proof:
            match given:
                case Some(_):
                    seen = 5
                case None:
                    seen = 5
    proof:
        assert seen == 0 ~ seen == 5
    return 0
`,
	"one that a loop within a loop changes": `fn f() -> int:
    ensure result == 0
    proof:
        mut seen: int = 0
    for i in range(3):
        invariant i >= 1 implies seen == 5
        for k in range(2):
            invariant (i >= 1 or k >= 1) implies seen == 5
            proof:
                if k < 9:
                    seen = 5
    proof:
        assert seen == 0 ~ seen == 5
    return 0
`,
}

// TestFalseClaims checks that a claim that is false is refused, and that nothing else is wrong with
// the program around it.
func TestFalseClaims(t *testing.T) {
	t.Parallel()
	for name, code := range falseClaims {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			var wrong, right []string
			for line := range strings.Lines(code) {
				is, other, both := strings.Cut(line, " ~ ")
				if !both {
					wrong, right = append(wrong, line), append(right, line)
					continue
				}
				begin := is[:len(is)-len(strings.TrimLeft(is, " "))]
				if word, _, _ := strings.Cut(strings.TrimSpace(is), " "); !strings.HasPrefix(strings.TrimSpace(other), word) {
					begin += word + " "
				}
				wrong, right = append(wrong, is+"\n"), append(right, begin+other)
			}
			if r := check(t, map[string]string{"a.sa": strings.Join(right, "")}); !r.OK {
				t.Errorf("what is right is refused: %v", r.Diagnostics)
			}
			r := check(t, map[string]string{"a.sa": strings.Join(wrong, "")})
			if r.OK || len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != "unproved" {
				t.Errorf("what is false passes, or is refused for another reason: %v", r.Diagnostics)
			}
		})
	}
}
