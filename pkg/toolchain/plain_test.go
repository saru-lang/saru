package toolchain

import (
	"strings"
	"testing"
)

// What a user writes first about the network and files needs no step of a proof: each call says what it
// adds to effects, and what is asked of the whole list follows from its parts.
func TestPlainPrograms(t *testing.T) {
	t.Parallel()
	const start = "use std::errors\nuse std::fs\nuse std::net\n\nfn ask(place: bytes, question: bytes) -> Result[bytes, errors.Problem]:\n    ensure "
	const once = "effects.connectCount() <= 1"
	const (
		open  = "    line = try net.connect(place)\n    mut answer: bytes = []\n"
		write = "    try line.write(question)\n"
		more  = "    try line.write(\"more\")\n"
		read  = "    _ = try line.read(mut answer, 4096)\n"
		end   = "    return Ok(answer)\n"
	)
	const loop = "    for _ in range(100):\n        invariant effects.connectCount() == 1 and effects.hasNoFileAccesses()\n        n = try line.read(mut answer, 4096)\n        if n == 0:\n            break\n"
	for name, c := range map[string]struct {
		says, does string
		holds      bool
	}{
		"it writes and reads":        {once + " and effects.hasNoFileAccesses()", open + write + read + end, true},
		"twice each":                 {once, open + write + read + more + read + end, true},
		"what it sends":              {"len(effects.sent()) <= 2 and (result is Err or effects.sent() == [question, \"more\"])", open + write + read + more + read + end, true},
		"it reads in a loop":         {once + " and effects.hasNoFileAccesses()", open + write + loop + end, true},
		"with TLS":                   {once, "    mut line = try net.connectTls(place, [])\n    mut answer: bytes = []\n" + write + read + "    try line.closeWriting()\n" + end, true},
		"why it fails":               {"effects.connectCount() == 1 and (result is Ok or effects.hasLost())", "    line = try net.connect(place)\n    safe = try line.startTlsWith(\"host\", net.newClientTls([]))\n    return Ok(question.clone()) if safe.protocol() is None else Ok([])\n", true},
		"a file in eight pieces":     {"effects.areFileAccesses()", "    file = try fs.open(place)\n    mut answer: bytes = []\n" + strings.Repeat("    _ = try file.read(mut answer, 100)\n", 8) + end, true},
		"a file and a connection":    {"effects.areFileAccesses()", "    file = try fs.open(place)\n    mut answer: bytes = []\n    _ = try file.read(mut answer, 100)\n    _ = net.connect(place) is Ok\n" + end, false},
		"it connects twice":          {once, open + write + "    other = try net.connect(place)\n    try other.write(question)\n" + end, false},
		"it sends something else":    {"result is Err or effects.sent() == [question, \"more\"]", open + more + read + write + end, false},
		"it sends too much":          {"len(effects.sent()) <= 2", open + write + more + write + end, false},
		"it fails without an effect": {"result is Ok or effects.hasLost()", open + write + "    if question == \"\":\n        return Err(errors.Invalid)\n" + end, false},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": start + c.says + "\n" + c.does})
			if r.OK != c.holds {
				t.Errorf("proved %v, not %v: %v", r.OK, c.holds, r.Diagnostics)
			}
			if !c.holds && len(r.Diagnostics) > 0 && !strings.Contains(r.Diagnostics[0].Message, "cannot prove") {
				t.Errorf("refused for %v", r.Diagnostics)
			}
		})
	}
}
