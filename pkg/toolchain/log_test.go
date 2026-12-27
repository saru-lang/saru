package toolchain

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

const logCode = `use std::encoding::json
use std::errors
use std::log
use std::os

fn all_(path: bytes, form: log.Form) -> Result[Void, errors.Problem]:
    ensure true
    to = try log.Logger.open(path, form)
    to.debug("nobody sees this")
    to.info("a \"new\" user\n")
    to.print("slow", [log.field("ms", -12), log.field("path", "/a b"), log.group("in", [log.field("x", 1), log.group("deep", [log.field("ok", true)])])], log.Warn)
    to.print("two\n2026-12-24T07:30:05Z ERROR lines", [log.field("a\nb", "c\nd"), json.Member("n", json.Number("1\n2"))])
    mine = try to.withFields([log.field("request", "17")])
    mine.error("gone")
    return Ok

impl f(s: bytes) -> int:
    log.print("begun", [log.field("n", 1)])
    try_ = os.setCurrentDirectory(s)
    if try_ is Err or all_("plain", log.Plain) is Err or all_("pairs", log.Pairs) is Err or all_("json", log.Json) is Err:
        return 1
    return 0
`

func TestLog(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	in := filepath.Join(t.TempDir(), "in")
	os.WriteFile(in, []byte(dir), 0o644)
	const at = `\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(\.\d+)?Z `
	c := exec.Command(program(t, logCode, "fn f(s: bytes) -> int:\n    ensure true\n", "f"), in)
	var out, said strings.Builder
	c.Stdout, c.Stderr = &out, &said
	if err := c.Run(); err != nil || out.String() != "0\n" || !regexp.MustCompile(`^`+at+`INFO begun n=1\n$`).MatchString(said.String()) {
		t.Fatalf("%q, %q, %v", out.String(), said.String(), err)
	}
	for form, want := range map[string]string{
		"plain": `INFO a "new" user
WARN slow ms=-12 path="/a b" in.x=1 in.deep.ok=true
INFO two
  2026-12-24T07:30:05Z ERROR lines "a\nb"="c\nd" n="1\n2"
ERROR gone request=17
`,
		"pairs": `level=INFO msg="a \"new\" user\n"
level=WARN msg=slow ms=-12 path="/a b" in.x=1 in.deep.ok=true
level=INFO msg="two\n2026-12-24T07:30:05Z ERROR lines" "a\nb"="c\nd" n="1\n2"
level=ERROR msg=gone request=17
`} {
		if got := regexp.MustCompile(`(?m)^(time=)?`+at).ReplaceAllString(text(t, filepath.Join(dir, form)), ""); got != want {
			t.Errorf("%s: got\n%s", form, got)
		}
	}
	var lines []string
	for line := range strings.Lines(text(t, filepath.Join(dir, "json"))) {
		var v map[string]any
		if err := json.Unmarshal([]byte(line), &v); err != nil || v["time"] == nil {
			t.Errorf("%s: %v", line, err)
		}
		delete(v, "time")
		b, _ := json.Marshal(v)
		lines = append(lines, string(b))
	}
	if s := strings.Join(lines, "\n"); s != `{"level":"INFO","msg":"a \"new\" user\n"}
{"in":{"deep":{"ok":true},"x":1},"level":"WARN","ms":-12,"msg":"slow","path":"/a b"}
{"a\nb":"c\nd","level":"INFO","msg":"two\n2026-12-24T07:30:05Z ERROR lines","n":"1\n2"}
{"level":"ERROR","msg":"gone","request":"17"}` {
		t.Errorf("got\n%s", s)
	}
}
