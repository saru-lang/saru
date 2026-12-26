package toolchain

import (
	"encoding/hex"
	"fmt"
	"html"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
	"unicode/utf8"
)

const markup = `use std::encoding::hex
use std::html
use std::strings

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    lines = strings.split(s, '\n')
    for i in range(len(lines)):
        a = hex.decode(lines[i])
        if a is None:
            break
        match string.of(a.value.clone()):
            case Some(text):
                out.append(hex.encode(html.unescape(text)))
                out.push(' ')
                out.append(hex.encode(html.escape(text)))
            case None:
                out.append("- ")
                out.append(hex.encode(html.escapeBytes(a.value)))
        out.push('\n')
    return out
`

func TestPagesAreThoseOfGo(t *testing.T) {
	t.Parallel()
	root, err := exec.Command("go", "env", "GOROOT").Output()
	if err != nil {
		t.Fatal(err)
	}
	table, err := os.ReadFile(filepath.Join(strings.TrimSpace(string(root)), "src", "html", "entity.go"))
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, m := range regexp.MustCompile(`"([a-zA-Z0-9]+;?)":`).FindAllStringSubmatch(string(table), -1) {
		names = append(names, m[1])
	}
	if len(names) < 2000 {
		t.Fatalf("Go has %d names", len(names))
	}
	var in, want strings.Builder
	ask := func(s string) {
		fmt.Fprintf(&in, "%x\n", s)
		read := "-" // what is no text is only written
		if utf8.ValidString(s) {
			read = hex.EncodeToString([]byte(html.UnescapeString(s)))
		}
		fmt.Fprintf(&want, "%s %s\n", read, hex.EncodeToString([]byte(html.EscapeString(s))))
	}
	for _, n := range names {
		ask("&" + n)
		ask("a&" + n + "b &" + strings.TrimSuffix(n, ";") + "=&" + n[:len(n)-1] + "x;")
	}
	// Go takes a number of one digit only with a ";".
	for n := range 0x400 {
		ask(fmt.Sprintf("&#%d;&#x%X; &#%02dg", n, n, n))
	}
	for _, n := range []int{0xd7ff, 0xd800, 0xdfff, 0xe000, 0xffff, 0x10000, 0x10ffff, 0x110000, 0x7fffffff} {
		ask(fmt.Sprintf("&#%d;&#X%x;", n, n))
	}
	r := rand.New(rand.NewSource(1))
	parts := []string{"&", "&&", "amp", ";", "lt", "gt;", "notit;", "#65;", "#x", "<", ">", "\"", "'", "é", "\xff", " ", "a", "&copy", "&NotEqualTilde;"}
	for range 5000 {
		s := ""
		for range r.Intn(8) {
			s += parts[r.Intn(len(parts))]
		}
		// Go drops "&#x" at some ends and keeps it at others.
		if !strings.Contains(s, "&#x") {
			ask(s)
		}
	}
	alike(t, markup, []byte(strings.TrimSuffix(in.String(), "\n")), []byte(strings.TrimSuffix(want.String(), "\n")))
}
