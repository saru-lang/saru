package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const acts = `type Step = Read(file: int, data: bytes) | Written(file: int, data: bytes) | Closed(file: int) implements Clone

type Act = Sent(line: int, data: bytes) | Received(line: int, data: bytes) | FileAccessed(step: Step) | Failed(line: bytes) implements Clone

fn main(args: List[bytes]) -> int:
    return len(args) % 2

`

// Several cases can have a field of one name. Which one is meant is known from a test
// that holds where the field is read, in promises and in code.
func TestFieldOfTheKnownCase(t *testing.T) {
	t.Parallel()
	const several, step = "several cases of Act have a field data", "several cases of Step have a field data"
	for name, c := range map[string]struct{ code, says string }{
		"if, and in a promise": {`fn amount(act: Act) -> int:
    ensure result == (len(act.data) if act is Received else 0)
    if act is Received:
        return len(act.data)
    return 0
`, ""},
		"after the other case is left out": {`fn sizeOf(act: Act) -> int:
    ensure act is not Sent or result == len(act.data)
    ensure act is Received implies result == 0 or len(act.data) == 0
    if act is not Sent:
        return 0
    elif act.line == 1:
        return len(act.data)
    else:
        return len(act.data)
`, ""},
		"the if of a list": {`fn received(acts: List[Act]) -> List[bytes]:
    ensure result == [act.data for act in acts if act is Received]
    return [act.data.clone() for act in acts if act is Received]

fn areSentOn(acts: List[Act], line: int) -> bool:
    ensure result == all(act is Sent implies act.line == line for act in acts)
    return all(act.line == line for act in acts if act is Sent)

fn sizes(acts: List[Act]) -> int:
    ensure result == sum(len(act.data) for act in acts if act is Sent)
    decreases len(acts)
    if len(acts) == 0:
        return 0
    return sizes(acts[:len(acts) - 1]) + (len(acts[len(acts) - 1].data) if acts[len(acts) - 1] is Sent else 0)
`, "the result fits in int"},
		"a case within a case": {`fn hasRead(act: Act, data: bytes) -> bool:
    ensure result == (act is FileAccessed and act.step is Read and act.step.data == data)
    return act is FileAccessed and act.step is Read and act.step.data == data
`, ""},
		"fields of one name with two types": {`fn areAlike(first: Act, second: Act) -> bool:
    ensure result == (first is Sent and second is Failed and len(second.line) == first.line)
    return first is Sent and second is Failed and len(second.line) == first.line
`, ""},
		"an element": {`fn first(acts: List[Act]) -> int:
    ensure len(acts) > 0 and acts[0] is Sent implies result == len(acts[0].data)
    if len(acts) > 0 and acts[0] is Sent:
        return len(acts[0].data)
    return 0
`, ""},
		"nothing is known": {`fn amount(act: Act) -> int:
    ensure true
    return len(act.data)
`, "act is Sent and ahead of act.data, or if act is Sent, or use match"},
		"after the others have returned": {`fn amount(act: Act) -> int:
    ensure true
    if act is not Sent:
        return 0
    return len(act.data)
`, ""},
		"after a branch that may not return": {`fn amount(act: Act, stops: bool) -> int:
    ensure true
    if act is not Sent:
        if stops:
            return 0
    return len(act.data)
`, several},
		"after a round that ends": {`fn amount(act: Act) -> int:
    ensure true
    for _ in range(2):
        if act is not Sent:
            break
    return len(act.data)
`, several},
		"after others have returned, and it changes": {`fn amount(act: Act, other: Act) -> int:
    ensure true
    mut now = act.clone()
    if now is not Sent:
        now = Sent(1, "")
    elif len(now.data) == 1:
        return 0
    now = other.clone()
    return len(now.data)
`, several},
		"a require": {`fn dataOf(act: Act) -> bytes:
    require act is Sent
    return act.data

fn amount(act: Act, step: Step) -> int:
    require act is Sent and step is Read
    require act.data == step.data
    ensure result == len(act.data) + step.file % 2
    return len(step.data) + step.file % 2

lemma isTheSame(act: Act):
    require act is Sent
    ensure dataOf(act) == act.data
    assert act.data == dataOf(act)
`, ""},
		"an assert": {`lemma isShort(acts: List[Act]):
    require len(acts) == 1 and acts[0] == Sent(1, "")
    ensure true
    assert acts[0] is Sent
    assert len(acts[0].data) == 0
`, ""},
		"an assert of something else": {`lemma isShort(acts: List[Act]):
    require len(acts) == 2 and acts[0] == Sent(1, "")
    ensure true
    assert acts[0] is Sent
    assert len(acts[1].data) >= 0
`, "acts[1] is Sent and ahead of acts[1].data"},
		"a require of what changes": {`fn turn(mut act: Act):
    require act is Sent
    ensure act.data == ""
    act = Received(1, "")
`, several},
		"or":            {"fn has(act: Act) -> bool:\n    return act is Sent or act.data == \"\"\n", several},
		"or of two":     {"fn has(act: Act) -> bool:\n    return (act is Sent or act is Received) and act.data == \"\"\n", several},
		"not":           {"fn has(act: Act) -> bool:\n    return act is not Sent and act.data == \"\"\n", several},
		"else":          {"fn amount(act: Act) -> int:\n    return 0 if act is Sent else len(act.data)\n", several},
		"to the right":  {"fn has(act: Act) -> bool:\n    return act.data == \"\" and act is Sent\n", several},
		"another value": {"fn has(act: Act, other: Act) -> bool:\n    return act is Sent and other.data == \"\"\n", several},
		"another step":  {"fn has(act: Act, step: Step) -> bool:\n    return step is Read and act is FileAccessed and act.step.data == \"\"\n", step},
		"another line": {`fn amount(act: Act) -> int:
    ensure act is Sent
    ensure result == len(act.data)
    return 0
`, several},
		"behind the if": {`fn amount(act: Act) -> int:
    ensure true
    mut n = 0
    if act is Sent:
        n = 1
    return len(act.data)
`, several},
		"a field that the case has not": {"fn has(act: Act) -> bool:\n    return act is Failed and act.data == \"\"\n", "act is known to be Failed here, which has no field data"},
		"a variable that changes": {`fn amount(act: Act, other: Act) -> int:
    ensure true
    mut now = act.clone()
    if now is Sent:
        now = other.clone()
        return len(now.data)
    return 0
`, several},
		"one that a call changes": {`fn turn(mut act: Act):
    ensure true
    act = Failed("")

fn amount(act: Act) -> int:
    ensure true
    mut now = act.clone()
    if now is Sent:
        turn(mut now)
        return len(now.data)
    return 0
`, several},
		"one that changes in a branch": {`fn amount(act: Act, other: Act, turns: bool) -> int:
    ensure true
    mut now = act.clone()
    if now is Sent:
        if turns:
            now = other.clone()
        return len(now.data)
    return 0
`, several},
		"one that changes in the branch that returns": {`fn amount(act: Act, other: Act, turns: bool) -> int:
    ensure true
    mut now = act.clone()
    if now is Sent:
        if turns:
            now = other.clone()
            return 1
        return len(now.data)
    return 0
`, ""},
		"one that changes later in a loop": {`fn amount(act: Act, other: Act) -> int:
    ensure true
    mut now = act.clone()
    mut n = 0
    if now is Sent:
        for _ in range(3):
            n = len(now.data)
            now = other.clone()
    return n
`, "the value is Sent"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			dir := t.TempDir()
			if err := os.WriteFile(filepath.Join(dir, "main.sa"), []byte(acts+c.code), 0o600); err != nil {
				t.Fatal(err)
			}
			r, err := Check(dir)
			if err != nil {
				t.Fatal(err)
			}
			if c.says == "" && len(r.Diagnostics) == 0 {
				return
			}
			var all []string
			for _, d := range r.Diagnostics {
				all = append(all, d.Message)
			}
			if said := strings.Join(all, "\n"); c.says == "" || !strings.Contains(said, c.says) {
				t.Errorf("want %q, got %q", c.says, said)
			}
		})
	}
}
