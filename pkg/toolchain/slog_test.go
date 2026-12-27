package toolchain

import (
	"encoding/json"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

const slogCode = `use std::encoding::json
use std::errors
use std::log::slog
use std::os

fn all_(path: bytes, form: slog.Form) -> Result[Void, errors.Problem]:
    ensure true
    log = try slog.Logger.open(path, form, slog.Info)
    log.debug("nobody sees this")
    log.info("a \"new\" user\n")
    log.print(slog.Warn, "slow", [slog.number("ms", -12), slog.text("path", "/a b"), slog.group("in", [slog.number("x", 1), slog.group("deep", [json.Member("ok", json.Bool(true))])])])
    mine = try log.withFields([slog.text("request", "17")])
    mine.error("gone")
    return Ok

impl f(s: bytes) -> int:
    try_ = os.setCurrentDirectory(s)
    if try_ is Err or all_("plain", slog.Plain) is Err or all_("json", slog.Json) is Err:
        return 1
    return 0
`

func TestStructuredLog(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	in := filepath.Join(t.TempDir(), "in")
	os.WriteFile(in, []byte(dir), 0o644)
	if out, err := output(t, program(t, slogCode, "fn f(s: bytes) -> int:\n    ensure true\n", "f"), in); err != nil || out != "0\n" {
		t.Fatalf("%q, %v", out, err)
	}
	got := regexp.MustCompile(`time=\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(\.\d+)?Z `).ReplaceAllString(text(t, filepath.Join(dir, "plain")), "")
	want := `level=INFO msg="a \"new\" user\n"
level=WARN msg=slow ms=-12 path="/a b" in.x=1 in.deep.ok=true
level=ERROR msg=gone request=17
`
	if got != want {
		t.Errorf("got\n%s", got)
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
{"level":"ERROR","msg":"gone","request":"17"}` {
		t.Errorf("got\n%s", s)
	}
}
