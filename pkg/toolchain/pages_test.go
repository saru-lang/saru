package toolchain

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"html"
	page "html/template"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

const pagePrograms = `use std::html::template
use std::encoding::binary
use std::encoding::json

fn asked(s: bytes, data: json.Value) -> bytes:
    ensure true
    match template.read("main", s):
        case Err(_):
            return "bad"
        case Ok(pages):
            match template.run(pages, "main", data):
                case Err(_):
                    return "none"
                case Ok(text):
                    return text

# The input is a JSON array, and then templates that are filled with each of its
# items. Each part has its length ahead of it.
impl f(s: bytes) -> bytes:
    mut out: bytes = []
    n = binary.big(s, 0, 4)
    if n < 0 or n > len(s) - 4:
        return out
    match json.read(s[4:4 + n]):
        case Err(_):
            return out
        case Ok(v):
            match v:
                case json.Array(items):
                    mut at = 4 + n
                    while at + 4 <= len(s):
                        invariant 0 <= at <= len(s)
                        decreases len(s) - at
                        m = binary.big(s, at, 4)
                        if m < 0 or m > len(s) - at - 4:
                            return out
                        for i in range(len(items)):
                            got = asked(s[at + 4:at + 4 + m], items[i].clone())
                            out.push(len(got) >> 24 & 255)
                            out.push(len(got) >> 16 & 255)
                            out.push(len(got) >> 8 & 255)
                            out.push(len(got) & 255)
                            out.append(got)
                        at += 4 + m
                case _:
                    return out
    return out
`

// A value in a page is what Go makes of it there, and what Go refuses is refused.
func TestPagesOfTemplates(t *testing.T) {
	t.Parallel()
	values := []string{"plain", "", "<b>x</b>", "</script><script>alert(1)</script>", `" onclick="alert(1)`, "' onclick='x", "a&amp;b", "-->", "]]>",
		"javascript:alert(1)", "JaVaScRiPt:alert(1)", " javascript:alert(1)", "java\tscript:alert(1)", "&#106;avascript:1", "data:text/html,x", "vbscript:x", ":x", "x:y",
		"http://a.example/b?c=d&e=f", "https://a.example/", "mailto:a@b.example", "/way/to", "a/b:c", "?q=1", "#part", "//host/x", "é ü", "100%", "%41", "`x`", "\\", "\u2028", "{{.}}"}
	texts := []struct{ text, kind string }{
		{"<p>{{.}}</p>", ""},
		{"<p>{{html .}}</p>", ""},
		{`<a title="{{.}}">x</a>`, ""},
		{`<a title='{{.}}' class=b>x</a>`, ""},
		{`<input disabled value="a{{.}}b"/>`, ""},
		{`<title>{{.}}</title>`, ""},
		{`<textarea>{{.}}</textarea>`, ""},
		{`<!-- a > b --><i>{{.}}</i>`, ""},
		{`<a href="{{.}}">x</a>`, "link"},
		{`<img src='{{.}}'>`, "link"},
		{`<a href="/find?q={{.}}&n=1">x</a>`, "link"},
		{`<a href="/find?q=1{{if .}}&r={{.}}{{end}}">x</a>`, "link"},
		{`<script>f({{.}});</script>`, "script"},
		{`<script>/* " */ var a = {{.}};` + "\n// it's\n" + `</script><b>{{.}}</b>`, "script"},
		{`{{if .}}<b>{{.}}</b>{{else}}<i>{{end}}`, ""},
		{`{{if .}}<a href="{{else}}<a title="{{end}}{{.}}">`, "refused"},
		{`{{if .}}"{{end}}<a title="{{.}}`, "refused"},
		{`<a href="{{.}}`, "refused"},
		{`{{range .}}<b {{end}}>`, "refused"},
		{`{{end}}`, "refused"},
		{`<a {{.}}="x">`, "unsafe"},
		{`<{{.}}>`, "unsafe"},
		{`<a title={{.}}>`, "attribute"},
		{`<a title=a{{.}}>`, "bare"},
		{`<a onclick="{{.}}">`, "unsafe"},
		{`<a style="{{.}}">`, "style"},
		{`<style>{{.}}</style>`, "style"},
		{`<!-- {{.}} -->`, "unsafe"},
		{"<script>`{{.}}`</script>", "unsafe"},
		{`<script>"{{.}}"</script>`, "text"},
		{`<a href="javascript:f({{.}})">`, "unsafe"},
		{`<iframe srcdoc="{{.}}"></iframe>`, "unsafe"},
	}
	data, err := json.Marshal(values)
	if err != nil {
		t.Fatal(err)
	}
	in := append(binary.BigEndian.AppendUint32(nil, uint32(len(data))), data...)
	for _, c := range texts {
		in = append(binary.BigEndian.AppendUint32(in, uint32(len(c.text))), c.text...)
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, in, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(program(t, pagePrograms, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), file).Output()
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range texts {
		g, failed := page.New("main").Parse(c.text)
		for _, v := range values {
			n := binary.BigEndian.Uint32(out)
			got := string(out[4 : 4+n])
			out = out[4+n:]
			var b bytes.Buffer
			if failed == nil {
				failed = g.Execute(&b, v)
			}
			want := b.String()
			if c.kind == "refused" && failed == nil {
				t.Fatalf("Go takes %s", c.text)
			}
			if c.kind == "refused" || c.kind == "unsafe" {
				if got != "bad" {
					t.Errorf("%s with %q is not refused: %s", c.text, v, got)
				}
				continue
			}
			if before, after, _ := strings.Cut(c.text, "{{.}}"); c.kind != "" && c.kind != "link" && c.kind != "script" {
				inside := strings.TrimSuffix(strings.TrimPrefix(got, before), after)
				if before+inside+after != got || !holds(inside, v, c.kind) {
					t.Errorf("%s with %q gives %s", c.text, v, got)
				}
				continue
			}
			if failed != nil {
				t.Fatalf("Go refuses %s: %v", c.text, failed)
			}
			got = comments.Replace(got)
			signs := strings.Count(got, "<") - strings.Count(want, "<")
			if c.kind != "script" {
				signs += strings.Count(got, `"`) - strings.Count(want, `"`)
			}
			if signs != 0 || !seenAlike(got, want, c.kind) {
				t.Errorf("%s with %q gives %s, and Go %s", c.text, v, got, want)
			}
		}
	}
}

// holds says whether a text in a place of a kind stands for v there, or in a
// style for nothing.
func holds(s, v, kind string) bool {
	switch kind {
	case "attribute":
		n := len(s)
		return n >= 2 && s[0] == '"' && s[n-1] == '"' && !strings.ContainsAny(s[1:n-1], `"<>`) && html.UnescapeString(s[1:n-1]) == v
	case "bare":
		return !strings.ContainsAny(s, " \t\n\"'`=<>") && html.UnescapeString(s) == v
	case "text":
		var got string
		return !strings.ContainsAny(s, "\"'`<>/") && json.Unmarshal([]byte(`"`+s+`"`), &got) == nil && got == v
	}
	return !strings.ContainsAny(s, "\"'`<>/:;(){}\\@&") && (s == v || s == "unset")
}

// comments are left out by Go.
var comments = strings.NewReplacer("<!-- a > b -->", "", `/* " */`, " ", "// it's", "")

// seenAlike compares what a browser makes of two pages. Go escapes more than it
// needs to, and shows another address in place of one that may do harm.
func seenAlike(got, want, kind string) bool {
	want = strings.ReplaceAll(want, "#ZgotmplZ", "#")
	if kind == "link" {
		got = strings.ReplaceAll(got, "&amp;#106;avascript:1", "#") // where "&amp;#106;" stands for no letter
		got, want = strings.ToLower(got), strings.ToLower(want)     // as the digits in %3C
	}
	if kind == "script" {
		a, x := insideScript(got)
		b, y := insideScript(want)
		if !reflect.DeepEqual(a, b) {
			return false
		}
		got, want = x, y
	}
	return html.UnescapeString(got) == html.UnescapeString(want)
}

// insideScript gives the value in a script, and the page without it.
func insideScript(s string) (v any, rest string) {
	start := strings.IndexAny(s, "(=") + 1
	end := strings.LastIndex(s[:strings.Index(s, "</script>")], ";")
	json.Unmarshal([]byte(strings.TrimSuffix(strings.TrimSpace(s[start:end]), ")")), &v)
	return v, s[:start] + s[end:]
}
