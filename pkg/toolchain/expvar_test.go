package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const counters = `use std::encoding::json
use std::metrics

fn count(vars: metrics.Registry, n: int):
    ensure true
    for _ in range(n):
        vars.add("asked", 2)
        vars.add("left", -1)

impl f(s: bytes) -> bytes:
    vars = metrics.Registry.new()
    vars.put("version", json.String("1.2"))
    vars.put("left", json.Bool(true))
    many(vars)
    vars.add("full", 0x7fffffffffffffff)
    vars.add("full", 5)
    vars.put("gone", json.Null)
    vars.remove("gone")
    mut out = vars.values().text()
    out.append(" nothing" if vars.get("gone") is None else " something")
    return out

fn many(vars: metrics.Registry):
    ensure true
    mut team: List[Coroutine] = []
    for _ in range(20):
        team.push(spawn count(vars, 1000))
`

// Nothing is lost when many coroutines count at once.
func TestCounters(t *testing.T) {
	t.Parallel()
	exe := program(t, counters, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	in := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(in, nil, 0o644); err != nil {
		t.Fatal(err)
	}
	const want = `{"version":"1.2","left":-20000,"asked":40000,"full":9223372036854775807} nothing`
	if out, err := output(t, exe, in); err != nil || strings.TrimSpace(out) != want {
		t.Fatalf("got %q, %v", out, err)
	}
}
