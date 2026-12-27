package toolchain

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"text/template"
)

const templates = `use std::text::template
use std::encoding::binary
use std::encoding::json

fn asked(s: bytes, data: json.Value) -> bytes:
    ensure true
    match template.parse("main", s):
        case Err(_):
            return "bad"
        case Ok(ts):
            match template.run(ts, "main", data):
                case Err(_):
                    return "none"
                case Ok(text):
                    mut out: bytes = []
                    out.append("ok ")
                    out.append(text)
                    return out

# The input is JSON, and then templates that are all filled with it. Each part has
# its length ahead of it.
impl f(s: bytes) -> bytes:
    mut out: bytes = []
    n = binary.readBig(s, 0, 4)
    if n < 0 or n > len(s) - 4:
        return out
    match json.parse(s[4:4 + n]):
        case Err(_):
            return out
        case Ok(data):
            mut at = 4 + n
            while at + 4 <= len(s):
                invariant 0 <= at <= len(s)
                decreases len(s) - at
                m = binary.readBig(s, at, 4)
                if m < 0 or m > len(s) - at - 4:
                    return out
                got = asked(s[at + 4:at + 4 + m], data.clone())
                out.push(len(got) >> 24 & 255)
                out.push(len(got) >> 16 & 255)
                out.push(len(got) >> 8 & 255)
                out.push(len(got) & 255)
                out.append(got)
                at += 4 + m
    return out
`

// phrases writes templates that Go and Saru understand alike.
type phrases struct{ *rand.Rand }

func (r phrases) one(of ...string) string { return of[r.IntN(len(of))] }

func (r phrases) value(depth int) string {
	if depth == 0 || r.IntN(3) == 0 {
		return r.one(".name", ".n", ".zero", ".list", ".yes", ".no", ".empty", "$.name", "$.n", "3", "-7", `"a\tb"`, "`raw`", "true", ".at.x", ".at.y")
	}
	a, b := r.value(depth-1), r.value(depth-1)
	return "(" + r.one("and "+a+" "+b, "or "+a+" "+b, "not "+a, "len .list", "len .name", "index .list 1", "index .at \"x\"",
		"slice .name 1 3", "slice .name 2", "eq .n 5", "eq .name \"Ada\" "+r.one(`"Bob"`, `"Ada & Bob"`), "ne .n 5", "lt .n 7", "ge .n .zero", "le .name \"B\"",
		"print "+a+" 5", `printf "%s|%-9s|%7s" .name .empty .plain`,
		`printf "%d%%|%05d|%-4d|%4d|%v" .n -7 .n .zero .yes`, `printf "%.1f|%08.3f|%-7.2f|%f" 2.5 -0.125 10.0 0.5`, "html .name", "urlquery .plain", "print .name | len") + ")"
}

func (r phrases) text(depth int, inRange bool) string {
	var b strings.Builder
	for range 1 + r.IntN(4) {
		b.WriteString(r.one("a ", " \n b", "x", "  ", "é{}", ""))
		open, end := r.one("{{", "{{- "), r.one("}}", " -}}")
		if depth == 0 {
			fmt.Fprint(&b, open, r.value(1), end)
			continue
		}
		within := func(in bool) string { return r.text(depth-1, in) }
		otherwise := ""
		if r.IntN(2) == 0 {
			otherwise = r.one("{{else}}", " {{- else -}} ") + within(inRange)
		}
		switch r.IntN(9) {
		case 0:
			fmt.Fprint(&b, open, "if ", r.value(2), end, within(inRange), otherwise, "{{end}}")
		case 1:
			fmt.Fprint(&b, open, "if ", r.value(1), end, within(inRange), "{{else if ", r.value(1), end, within(inRange), otherwise, "{{end}}")
		case 2:
			fmt.Fprint(&b, open, "with $x := ", r.value(1), end, "{{$x}}", otherwise, "{{end}}")
		case 3:
			fmt.Fprint(&b, open, "range .rows", end, within(true), otherwise, "{{end}}")
		case 4:
			fmt.Fprint(&b, open, "range $i, $x := .list", end, "{{$i}}={{$x}},", otherwise, "{{end}}")
		case 5:
			fmt.Fprint(&b, open, "$v := ", r.value(1), end, "{{$v}}{{$v = ", r.value(1), "}}{{$v}}")
		case 6:
			fmt.Fprint(&b, open, "template \"part\" .", end, "{{/* a word */}}")
		case 7:
			if inRange {
				fmt.Fprint(&b, open, "if ", r.value(1), end, r.one("{{break}}", "{{continue}}"), "{{end}}")
			}
		default:
			fmt.Fprint(&b, open, r.value(2), end)
		}
	}
	return b.String()
}

// What a template gives is what Go gives, and what Go refuses is refused. Go shows
// null and lists in a way of its own, so none are shown here.
func TestTemplates(t *testing.T) {
	t.Parallel()
	const data = `{"name":"Ada & Bob","plain":"a/b","n":5,"zero":0,"yes":true,"no":false,"empty":"","list":["p","q","r"],"at":{"x":1,"y":"<z>"},
"rows":[{"name":"one","n":1,"zero":0,"yes":true,"no":false,"empty":"","plain":"p","list":["u","v"],"rows":[],"at":{"x":4,"y":"w"}},
{"name":"three","n":7,"zero":0,"yes":false,"no":true,"empty":"","plain":"q","list":["s","t"],"rows":[],"at":{"x":5,"y":"k"}}]}`
	var values any
	d := json.NewDecoder(strings.NewReader(data))
	d.UseNumber()
	if err := d.Decode(&values); err != nil {
		t.Fatal(err)
	}
	r := phrases{rand.New(rand.NewPCG(13, 14))}
	in := append(binary.BigEndian.AppendUint32(nil, uint32(len(data))), data...)
	var texts, wants []string
	add := func(text string) bool {
		want := "bad"
		if g, err := template.New("main").Parse(text); err == nil {
			var b bytes.Buffer
			want = "none"
			if g.Execute(&b, whole(values)) == nil {
				want = "ok " + b.String()
			}
		}
		if strings.ContainsAny(want, "[") || strings.Contains(want, "map") || strings.Contains(want, "<no value>") {
			return false
		}
		texts, wants = append(texts, text), append(wants, want)
		in = append(binary.BigEndian.AppendUint32(in, uint32(len(text))), text...)
		return true
	}
	for _, text := range []string{"", "{{", "{{end}}", "{{if}}{{end}}", "{{if .n}}", "{{.n", "{{template \"no\"}}", "{{define \"x\"}}{{end}}", "a{{else}}",
		"{{block \"b\" .}}in {{.n}}{{end}}", "{{define \"b\"}}new{{end}}{{template \"b\"}}", "{{index .list 9}}", "{{lt .n \"a\"}}", "{{.name.x}}", "{{unknown}}", "{{\"a}}"} {
		add(text)
	}
	for n := 0; n < 1500; {
		if add(`{{define "part"}}<{{.n}}>{{end}}` + r.text(2, false)) {
			n++
		}
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, in, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(program(t, templates, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), file).Output()
	if err != nil {
		t.Fatal(err)
	}
	fine, wrong := 0, 0
	for i, want := range wants {
		n := binary.BigEndian.Uint32(out)
		got := string(out[4 : 4+n])
		if out = out[4+n:]; got != want {
			if t.Errorf("%s\ngives %q, not %q", texts[i], got, want); wrong > 8 {
				t.FailNow()
			}
			wrong++
		}
		if strings.HasPrefix(want, "ok") {
			fine++
		}
	}
	t.Logf("%d of %d templates give a text", fine, len(wants))
}

// whole gives numbers as Go's templates compare them.
func whole(v any) any {
	switch v := v.(type) {
	case json.Number:
		n, _ := v.Int64()
		return int(n)
	case []any:
		for i := range v {
			v[i] = whole(v[i])
		}
	case map[string]any:
		for k := range v {
			v[k] = whole(v[k])
		}
	}
	return v
}
