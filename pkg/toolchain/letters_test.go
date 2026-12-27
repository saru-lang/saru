package toolchain

import (
	"bytes"
	"fmt"
	"io"
	"math/rand"
	"mime"
	"mime/multipart"
	"net/http"
	"net/http/cookiejar"
	"net/mail"
	"net/url"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// letters answers records that end with a zero byte. The first byte of one says
// what to do with the fields after it, which have a one between them.
const letters = `use std::mime
use std::mime::multipart
use std::net::http::cookiejar
use std::net::mail
use std::net::textproto
use std::net::url
use std::strconv
use std::strings
use std::time

fn address(mut out: bytes, a: mail.Address):
    ensure true
    out.append(a.name)
    out.push(1)
    out.append(a.at)

fn part(mut out: bytes, p: multipart.Part):
    ensure true
    match multipart.nameOf(p):
        case Some(name):
            out.append(name)
        case None:
            out.append("-")
    out.push(1)
    match multipart.fileOf(p):
        case Some(name):
            out.append(name)
        case None:
            out.append("-")
    out.push(1)
    out.append(p.data)
    out.push(1)

fn one(mut out: bytes, kind: int, a: bytes, b: bytes):
    ensure true
    if kind == 'r':
        match url.parse(a):
            case Some(base):
                match url.resolve(base, b):
                    case Some(u):
                        out.append(url.format(u))
                    case None:
                        out.append("-")
            case None:
                out.append("?")
    elif kind == 'a':
        match mail.parse(a):
            case Some(x):
                address(mut out, x)
            case None:
                out.append("-")
    elif kind == 'l':
        match mail.parseList(a):
            case Some(xs):
                for i in range(len(xs)):
                    address(mut out, xs[i])
                    out.push(1)
            case None:
                out.append("-")
    elif kind == 'f':
        name = string.of(a.clone())
        at = string.of(b.clone())
        if name is Some and at is Some:
            out.append(mail.format(mail.Address(name.value.clone(), at.value.clone())))
    elif kind == 'd':
        match mail.parseDate(a):
            case Some(m):
                strconv.appendInt(mut out, time.unix(time.timeOf(m), time.millisecond))
                out.push(1)
                out.append(mail.formatDate(m))
            case None:
                out.append("-")
    elif kind == 'e':
        out.append(mime.encodeWords(a))
    elif kind == 'w':
        out.append(mime.decodeWords(a))
    elif kind == 'h':
        match textproto.read(a, 0):
            case Ok(head):
                for i in range(len(head.headers)):
                    out.append(head.headers[i].name)
                    out.push(1)
                    out.append(head.headers[i].value)
                    out.push(1)
            case Err(_):
                out.append("-")
    elif kind == 'p':
        if multipart.isMark(a):
            match multipart.read(b, a):
                case Ok(ps):
                    for i in range(len(ps)):
                        part(mut out, ps[i])
                case Err(why):
                    if why is multipart.Cut:
                        out.append("cut")
                    else:
                        out.append("bad")
    elif kind == 'q':
        if textproto.isText(a):
            ps = [multipart.field(a, b), multipart.file("photo", a, "text/plain", b)]
            out.append(multipart.write(ps, "marked"))
    elif kind == 'k':
        match mime.parse(a):
            case Some(_):
                match multipart.markOf(a):
                    case Some(mark):
                        out.append(mark)
                    case None:
                        out.append("none")
            case None:
                out.append("-")

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    records = strings.split(s, 0)
    for i in range(len(records)):
        r = records[i]
        if len(r) > 0:
            match strings.cut(r[1:], "\x01"):
                case Some(c):
                    one(mut out, r[0], c.before, c.after)
                case None:
                    one(mut out, r[0], r[1:], "")
            out.push(0)
    return out
`

// answers asks the program for each record and gives what it says.
func answers(t *testing.T, exe string, records []string) []string {
	t.Helper()
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, []byte(strings.Join(records, "\x00")), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, file)
	got := strings.Split(strings.TrimSuffix(strings.TrimSuffix(out, "\n"), "\x00"), "\x00")
	if err != nil || len(got) != len(records) {
		t.Fatalf("%d answers to %d records, %v", len(got), len(records), err)
	}
	return got
}

func TestLettersAreThoseOfGo(t *testing.T) {
	t.Parallel()
	exe := program(t, letters, bytesToBytes, "f")
	var records, want []string
	ask := func(record, answer string) {
		records, want = append(records, record), append(want, answer)
	}

	for _, base := range []string{"http://a/b/c/d;p?q", "https://ex.com", "http://ann@ex.com:8080/y/?z=1", "http://ex.com/a//b/"} {
		b, _ := url.Parse(base)
		for _, ref := range []string{"g", "./g", "g/", "/g", "//g", "//g:81/x", "?y", "g?y", "#s", "g#s", "", ".", "./", "..", "../", "../g", "../..", "../../../g", "/./g", "/../g", "g.", "..g", "./../g", "g;x=1/../y", "http://other.org/z", "https:"} {
			u, err := b.Parse(ref)
			if err != nil || u.Opaque != "" || u.Host == "" {
				continue
			}
			if u.Path == "" {
				u.Path = "/"
			}
			ask("r"+base+"\x01"+ref, u.String())
		}
	}

	for _, a := range []string{
		"ann@example.com", "<ann@example.com>", "Ann Lee <ann@example.com>", `"Lee, Ann" <ann@example.com>`, " Ann  Lee  <ann@example.com> ",
		`"a \"b\" c" <a.b+c@x.y>`, "=?utf-8?q?J=C3=B6rg?= <j@x.de>", "=?iso-8859-1?B?SvZyZw==?= Doe <j@x.de>", "Jörg <j@x.de>", `"quoted local"@x.y`,
		"J\xf6rg <j@x.de>", "\"J\xf6rg\" <j@x.de>", "j\xf6@x.de", "j@\xf6.de", "\"J\\ö\\\"rg\" <jö@x.de>",
		"ann@[127.0.0.1]", "ann", "@x.y", "ann@", "Ann <ann@x.y", "Ann ann@x.y", "<>", "", "a..b@x.y", ".a@x.y", "a@x..y", "Ann (who?) <ann@x.y>",
	} {
		answer := "-"
		if got, err := mail.ParseAddress(a); err == nil {
			answer = got.Name + "\x01" + got.Address
		}
		ask("a"+a, answer)
	}
	for _, list := range []string{"ann@x.y, Bob <bob@x.y>", `"A, B" <c@d.e>,f@g.h`, "Friends: ann@x.y, bob@x.y;", "ann@x.y,, bob@x.y", "ann@x.y; bob@x.y", "a@b.c, d"} {
		answer := "-"
		if got, err := mail.ParseAddressList(list); err == nil {
			answer = ""
			for _, a := range got {
				answer += a.Name + "\x01" + a.Address + "\x01"
			}
		}
		ask("l"+list, answer)
	}
	for _, d := range []string{"Wed, 23 Dec 2026 19:04:05 +0100", "23 Dec 2026 19:04:05 -0730", "Tue, 1 Jul 03 10:52 GMT", "Fri, 21 Nov 97 09:55:06 -0600", "30 Feb 2026 10:00:00 +0000", "someday", ""} {
		answer := "-"
		if got, err := mail.ParseDate(d); err == nil {
			answer = strconv.FormatInt(got.UnixMilli(), 10) + "\x01" + got.Format("Mon, 02 Jan 2006 15:04:05 -0700")
		}
		ask("d"+d, answer)
	}
	for _, w := range []string{"plain", "=?utf-8?q?a_b=20c?=", "=?UTF-8?B?w7bDpA==?= x", "=?utf-8?q?a?= =?utf-8?q?b?=", "=?utf-8?q?a?= c =?utf-8?q?b?=", "=?utf-8?x?a?=", "=?utf-8?q?a", "=?koi8-r?q?a?=", "=?iso-8859-1?q?=E9t=E9?="} {
		answer, err := new(mime.WordDecoder).DecodeHeader(w)
		if err != nil {
			answer = w
		}
		ask("w"+w, answer)
	}
	for _, h := range []string{"A: b\r\nC:d \r\n\r\nrest", "A: b\n more\n\tand more\nC: d\n\n", "\r\n", "A\r\n\r\n", "A:\r\n\r\n"} {
		answer := "-"
		if m, err := mail.ReadMessage(strings.NewReader(h)); err == nil {
			answer = ""
			for _, name := range []string{"A", "C"} {
				if v, ok := m.Header[name]; ok {
					answer += name + "\x01" + v[0] + "\x01"
				}
			}
		} else if h == "\r\n" {
			answer = ""
		}
		ask("h"+h, answer)
	}
	for _, k := range []string{"multipart/form-data; boundary=abc", `multipart/mixed; charset=x; boundary="a b"`, "text/plain; boundary=x", "multipart/mixed", ".js", ""} {
		answer := "none"
		if kind, ps, err := mime.ParseMediaType(k); k == "" {
			answer = "-"
		} else if err == nil && strings.HasPrefix(kind, "multipart/") && ps["boundary"] != "" {
			answer = ps["boundary"]
		}
		if k != "" {
			ask("k"+k, answer)
		}
	}

	r := rand.New(rand.NewSource(3))
	text := func(n int) string {
		out := make([]byte, r.Intn(n))
		for i := range out {
			out[i] = "ab -\r\n\"\\;=.c"[r.Intn(12)]
		}
		return string(out)
	}
	for range 40 {
		var b bytes.Buffer
		w := multipart.NewWriter(&b)
		answer := ""
		for i := range r.Intn(4) {
			data := text(60)
			if i%2 == 0 {
				p, _ := w.CreateFormField("n" + strconv.Itoa(i))
				io.WriteString(p, data)
				answer += "n" + strconv.Itoa(i) + "\x01-\x01" + data + "\x01"
			} else {
				p, _ := w.CreateFormFile("n"+strconv.Itoa(i), `a "b".txt`)
				io.WriteString(p, data)
				answer += "n" + strconv.Itoa(i) + "\x01" + `a "b".txt` + "\x01" + data + "\x01"
			}
		}
		w.Close()
		if answer == "" {
			continue
		}
		ask("p"+w.Boundary()+"\x01"+b.String(), answer)
		ask("p"+w.Boundary()+"\x01"+b.String()[:b.Len()-6-r.Intn(10)], "cut")
	}
	for i, got := range answers(t, exe, records) {
		if got != want[i] {
			t.Errorf("%q gives %q, and Go %q", records[i], got, want[i])
		}
	}

	// What we write, Go reads.
	records = nil
	names := []string{"Jörg Müller", "plain", "=?odd?=", "名前がとても長いので二つ以上の語に分けなければならない人の名前です", "tab\tand", " ends "}
	for _, name := range names {
		records = append(records, "e"+name, "f"+name+"\x01ann@example.com", "q"+name+"\x01data of\r\n--mark "+name)
	}
	for i, got := range answers(t, exe, records) {
		name := names[i/3]
		switch i % 3 {
		case 0:
			if back, err := new(mime.WordDecoder).DecodeHeader(got); err != nil || back != name {
				t.Errorf("%q encoded as %q is %q to Go, %v", name, got, back, err)
			}
			for _, word := range strings.Fields(got) {
				if len(word) > 75 {
					t.Errorf("a word of %d bytes", len(word))
				}
			}
		case 1:
			if back, err := mail.ParseAddress(got); err != nil || back.Name != name || back.Address != "ann@example.com" {
				t.Errorf("%q written as %q is %v to Go, %v", name, got, back, err)
			}
		case 2:
			form, err := multipart.NewReader(strings.NewReader(got), "marked").ReadForm(1 << 20)
			if err != nil || form.Value[name] == nil && name != " ends " || len(form.File["photo"]) != 1 || form.File["photo"][0].Filename != name {
				t.Errorf("Go reads %q as %v, %v", got, form, err)
			}
		}
	}
}

// jar takes lines "address <tab> value of Set-Cookie", all at one time, and for
// one without a value it says which cookies go there.
const jar = `use std::net::http::cookiejar
use std::net::url
use std::strings
use std::time

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut jar = cookiejar.new()
    now = time.ofUnix(1766577600, time.second)
    lines = strings.split(s, '\n')
    for i in range(len(lines)):
        match strings.cut(lines[i], "\t"):
            case Some(c):
                match url.parse(c.before):
                    case Some(u):
                        if len(c.after) == 0:
                            out.append(jar.header(u, now))
                            out.push('\n')
                        else:
                            mut given: List[bytes] = []
                            given.push(c.after.clone())
                            jar.add(u, given, now)
                    case None:
                        out.append("?")
            case None:
                pass
    return out
`

// lastLabels says that nobody owns a name without a dot.
type lastLabels struct{}

func (lastLabels) PublicSuffix(domain string) string {
	return domain[strings.LastIndexByte(domain, '.')+1:]
}
func (lastLabels) String() string { return "last labels" }

func TestCookiesAreThoseOfGo(t *testing.T) {
	t.Parallel()
	exe := program(t, jar, bytesToBytes, "f")
	places := []string{"http://ex.com/", "https://ex.com/a/b/c", "http://www.ex.com/a", "http://a.www.ex.com/a/b", "http://org.com/", "http://127.0.0.1/", "http://ex.com/ab", "https://other.net/x/"}
	pick := func(r *rand.Rand, from ...string) string { return from[r.Intn(len(from))] }
	for seed := range int64(60) {
		r := rand.New(rand.NewSource(seed))
		theirs, _ := cookiejar.New(&cookiejar.Options{PublicSuffixList: lastLabels{}})
		var in, want strings.Builder
		for range 12 {
			at := pick(r, places...)
			u, _ := url.Parse(at)
			// To Go a cookie for a host alone takes the place of one for all
			// hosts below it. Here they are two, as they are to browsers.
			domain := pick(r, "", "", "", "; Domain=ex.com", "; domain=.ex.com", "; Domain=www.ex.com", "; Domain=com", "; Domain=EX.com", "; Domain=127.0.0.1")
			line := pick(r, "a", "b", "c", "a", "b", "c", "é", "a b") + strconv.Itoa(min(1, len(domain))) + "=" + pick(r, "1", "2", "x y", "") + domain
			line += pick(r, "", "", "; Path=/", "; path=/a", "; Path=/a/", "; Path=a")
			line += pick(r, "", "", "; Max-Age=60", "; Max-Age=0", "; Max-Age=-1", "; Expires=Sun, 06 Nov 1994 08:49:37 GMT", "; Expires=Fri, 31-Dec-2060 23:59:59 GMT")
			// Go takes a cookie that only HTTPS may carry from plain HTTP as well.
			if u.Scheme == "https" {
				line += pick(r, "", "", "; Secure")
			}
			fmt.Fprintf(&in, "%s\t%s\n", at, line)
			if c, err := http.ParseSetCookie(line); err == nil {
				theirs.SetCookies(u, []*http.Cookie{c})
			}
		}
		for _, at := range places {
			u, _ := url.Parse(at)
			fmt.Fprintf(&in, "%s\t\n", at)
			var all []string
			for _, c := range theirs.Cookies(u) {
				all = append(all, c.Name+"="+c.Value)
			}
			fmt.Fprintln(&want, strings.Join(all, "; "))
		}
		file := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(file, []byte(in.String()), 0o644); err != nil {
			t.Fatal(err)
		}
		if out, err := output(t, exe, file); err != nil || strings.TrimRight(out, "\n") != strings.TrimRight(want.String(), "\n") {
			t.Fatalf("%v; after\n%s\ngot\n%s\nwant\n%s", err, in.String(), out, want.String())
		}
	}
	// A path that is no text belongs to no address. Go forgets it and sends the cookie more
	// widely than the server has asked for.
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, []byte("http://ex.com/a\ta=\xff; Path=/a\nhttp://ex.com/a\tb=1; Path=/\xff\nhttp://ex.com/a\t\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := output(t, exe, file); err != nil || out != "a=\xff\n" {
		t.Errorf("%q, %v", out, err)
	}
}
