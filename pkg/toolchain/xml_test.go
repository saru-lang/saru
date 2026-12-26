package toolchain

import (
	"encoding/xml"
	"fmt"
	"io"
	"math/rand"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const xmlCode = `use std::encoding::xml

# The text of all <name> right in the root, and then the document once more.
impl f(s: bytes) -> bytes:
    if len(s) >= 0x100000000:
        return []
    document = xml.read(s)
    match document:
        case Ok(nodes):
            mut out: bytes = []
            if not xml.isDocument(nodes):
                return out
            root = xml.root(nodes)
            match xml.attribute(root, "id"):
                case Some(value):
                    out.append(value)
                case None:
                    out.push('-')
            named = xml.children(root, "name")
            for i in range(len(named)):
                out.push(' ')
                out.append(xml.textOf(named[i]))
            out.push(1)
            again = xml.write(nodes)
            out.append(again)
            return out
        case Err(_):
            return "bad".clone()
`

// xmlParts gives what a document says, with neighbouring texts as one.
func xmlParts(s string) (out []string, err error) {
	d := xml.NewDecoder(strings.NewReader(s))
	depth, text := 0, ""
	flush := func() {
		if text != "" && (depth > 0 || strings.TrimSpace(text) != "") {
			out = append(out, "text "+text)
		}
		text = ""
	}
	name := func(n xml.Name) string { return n.Space + ":" + n.Local }
	for {
		t, err := d.RawToken()
		if err == io.EOF {
			flush()
			return out, nil
		}
		if err != nil {
			return nil, err
		}
		if c, ok := t.(xml.CharData); ok {
			text += string(c)
			continue
		}
		flush()
		switch t := t.(type) {
		case xml.StartElement:
			depth++
			line := "start " + name(t.Name)
			for _, a := range t.Attr {
				line += fmt.Sprintf(" %s=%q", name(a.Name), a.Value)
			}
			out = append(out, line)
		case xml.EndElement:
			depth--
			out = append(out, "end "+name(t.Name))
		case xml.Comment:
			out = append(out, "comment "+string(t))
		case xml.ProcInst:
			out = append(out, "tells "+t.Target+" "+string(t.Inst))
		case xml.Directive:
			out = append(out, "directive "+string(t))
		}
	}
}

func TestXML(t *testing.T) {
	t.Parallel()
	exe := program(t, xmlCode, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	run := func(s string) string {
		t.Helper()
		in := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(in, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := output(t, exe, in)
		if err != nil {
			t.Fatalf("%q: %v", s, err)
		}
		return strings.TrimSuffix(out, "\n")
	}
	r := rand.New(rand.NewSource(11))
	pick := func(of ...string) string { return of[r.Intn(len(of))] }
	var element func(deep int) string
	element = func(deep int) string {
		name := pick("a", "svg:path", "名字", "_x-1.y")
		s := "<" + name
		for i := range r.Intn(3) {
			s += fmt.Sprintf(" %s%d = %s", pick("k", "xml:lang"), i, pick(`"v"`, `'say "hi"'`, `"&lt;&amp;&#x4e2d;&#9;"`, `""`))
		}
		if r.Intn(4) == 0 {
			return s + "/>"
		}
		s += ">"
		for range r.Intn(5) {
			if r.Intn(2) == 0 && deep > 0 {
				s += element(deep - 1)
			} else {
				s += pick("text", " \r\n ", "a &gt; b &#65;", "<![CDATA[<raw> & ]]>", "<!-- a - b -->", "<?go on now?>", "中文 and ü")
			}
		}
		return s + "</" + name + "\n>"
	}
	for range 60 {
		s := pick("", "\ufeff", "<?xml version=\"1.0\"?>\n<!DOCTYPE note [<!ENTITY x \"y>\">]>\n") + element(4) + pick("", "\n", "<!--end-->")
		want, err := xmlParts(strings.TrimPrefix(s, "\ufeff"))
		if err != nil {
			t.Fatal(err, s)
		}
		_, again, ok := strings.Cut(run(s), "\x01")
		got, err := xmlParts(again)
		if !ok || err != nil || strings.Join(got, "\n") != strings.Join(want, "\n") {
			t.Errorf("%q\nbecame %q, %v\n%q\nnot %q", s, again, err, got, want)
		}
	}
	if got, _, _ := strings.Cut(run(`<all id="7&quot;"><name>one</name><other/><name>t<b>w</b>o</name></all>`), "\x01"); got != `7" one two` {
		t.Errorf("found %q", got)
	}
	for _, s := range []string{"", "text", "<a>", "<a></b>", "<a/><b/>", "<a b=c/>", `<a b="1" b="2"/>`, "<a>&none;</a>", "<a>]]></a>", "<a>\x01</a>", "<a>\xff</a>", "<a><!-- -- --></a>", `<a b="<"/>`, "<1/>", "<a>&#0;</a>", strings.Repeat("<a>", 1001) + strings.Repeat("</a>", 1001)} {
		if got := run(s); got != "bad" {
			t.Errorf("%.40q gives %.60q", s, got)
		}
	}
}

const xmlSpaces = `use std::encoding::xml

fn say(mut out: bytes, name: Option[xml.FullName]):
    ensure true
    match name:
        case Some(full):
            out.append(full.space)
            out.push('|')
            out.append(full.name)
        case None:
            out.push('?')
    out.push('\n')

fn walk(mut out: bytes, s: xml.Scope, n: xml.Node, deep: int):
    ensure true
    decreases deep
    match n:
        case xml.Element(name, attributes, children):
            here = xml.inner(s, attributes)
            say(mut out, xml.elementName(here, name))
            for i in range(len(attributes)):
                say(mut out, xml.attributeName(here, attributes[i].name))
            if deep > 0:
                for i in range(len(children)):
                    walk(mut out, here, children[i], deep - 1)
        case _:
            pass

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) >= 0x100000000:
        return out
    match xml.read(s):
        case Ok(nodes):
            if xml.isDocument(nodes):
                walk(mut out, xml.outermost(), xml.root(nodes), 100)
        case Err(_):
            pass
    return out
`

// Go gives the prefix of a name whose address nobody says, and gives "xmlns" a
// short address of its own.
func TestXMLSpaces(t *testing.T) {
	t.Parallel()
	exe := program(t, xmlSpaces, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	r := rand.New(rand.NewSource(12))
	pick := func(of ...string) string { return of[r.Intn(len(of))] }
	var element func(deep int) string
	element = func(deep int) string {
		name := pick("a", "p:a", "q:b", "xml:c", "d")
		s := "<" + name
		for _, a := range r.Perm(6)[:r.Intn(5)] {
			s += []string{` xmlns="` + pick("", "urn:1", "urn:2") + `"`, ` xmlns:p="` + pick("urn:3", "urn:1") + `"`, ` xmlns:q="urn:4"`, ` k="v"`, ` p:k="v"`, ` xml:lang="en"`}[a]
		}
		s += ">"
		for range r.Intn(4) {
			if deep > 0 {
				s += element(deep-1) + pick("", " ")
			}
		}
		return s + "</" + name + ">"
	}
	for range 40 {
		s := element(5)
		var want strings.Builder
		say := func(n xml.Name) {
			switch n.Space {
			case "p", "q":
				want.WriteString("?\n")
				return
			case "xml":
				n.Space = "http://www.w3.org/XML/1998/namespace"
			case "xmlns":
				n.Space = "http://www.w3.org/2000/xmlns/"
			}
			fmt.Fprintf(&want, "%s|%s\n", n.Space, n.Local)
		}
		for d := xml.NewDecoder(strings.NewReader(s)); ; {
			token, err := d.Token()
			if err == io.EOF {
				break
			} else if err != nil {
				t.Fatal(err, s)
			}
			if e, ok := token.(xml.StartElement); ok {
				say(e.Name)
				for _, a := range e.Attr {
					say(a.Name)
				}
			}
		}
		in := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(in, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
		if got, err := output(t, exe, in); err != nil || got != want.String() {
			t.Fatalf("%s\n%s\nnot\n%s%v", s, got, want.String(), err)
		}
	}
}
