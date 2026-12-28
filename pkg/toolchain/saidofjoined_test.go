package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

// What a def says of all elements of a list, of any, or adds up over them is known of lists
// that are joined without a law or a proof, however many calls each gave a part.
func TestWhatIsSaidOfJoinedLists(t *testing.T) {
	t.Parallel()
	const spec = `
type Step = Opened(file: int) | Read(file: int, data: bytes) | Failed(why: int) implements Clone

fn areQuiet(steps: List[Step]) -> bool:
    return all(s is not Failed or s.why > 0 for s in steps)

fn hasOther(steps: List[Step], file: int) -> bool:
    return any(s is Opened and s.file != file for s in steps)

fn failures(steps: List[Step]) -> int:
    return sum(1 for s in steps if s is Failed and s.why == 0)

fn total(steps: List[Step]) -> int:
    return sum(s.why if s is Failed else 0 for s in steps)

fn opened(steps: List[Step]) -> List[int]:
    return [s.file for s in steps if s is Opened]

fn step(file: int, why: int) -> List[Step]:
    require 0 <= why
    ensure result == ([Read(file, "a")] if why == 0 else [Failed(why)])
`
	const code = `
impl step(file: int, why: int) -> List[Step]:
    if why == 0:
        return [Read(file, "a")]
    return [Failed(why)]
`
	try := func(claim string) string {
		return "\nfn steps(file: int, a: int, b: int, c: int) -> List[Step]:\n    require 0 <= a and 0 <= b and 0 <= c\n    ensure " + claim +
			"\n    mut out: List[Step] = []\n    out.append(step(file, a))\n    out.append(step(file, b))\n    out.append(step(file, c))\n    return out\n"
	}
	for claim, holds := range map[string]bool{
		"areQuiet(result)":           true,
		"not hasOther(result, file)": true,
		"failures(result) == 0":      true,
		"total(result) == a + b + c": true,
		"opened(result) == []":       true,
		"not areQuiet(result)":       false,
		"hasOther(result, file)":     false,
		"failures(result) == 1":      false,
		"total(result) == a + b":     false,
		"opened(result) == [file]":   false,
	} {
		t.Run(claim, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": strings.TrimPrefix(spec, "\n"), "a.sa": strings.TrimPrefix(code+try(claim), "\n")})
			if r.OK != holds {
				t.Error(fmt.Sprint(r.Diagnostics))
			}
		})
	}
}
