package toolchain

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
	"time"
)

const lined = `use std.encoding.json
use std.strings

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    for line in strings.split(s, '\n'):
        for indent in ["  ", "\t", ""]:
            match json.read(line):
                case Ok(v):
                    text = json.writeLines(v, indent)
                    out.append(text)
                    if json.read(text) != Ok(v):
                        out.append("another value")
                case Err(_):
                    out.append("bad")
            out.push('\n')
    return out
`

func TestLinesOfJSONAreThoseOfGo(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	var value func(deep int) string
	value = func(deep int) string {
		kind := r.Intn(7)
		if deep == 0 {
			kind = r.Intn(5)
		}
		var parts []string
		switch kind {
		case 0, 1, 2:
			return []string{"null", "true", "-1.5e3"}[kind]
		case 3, 4:
			return []string{`"a \"b\" , {}"`, `""`}[kind-3]
		case 5:
			for range r.Intn(4) {
				parts = append(parts, value(deep-1))
			}
			return "[" + strings.Join(parts, " , ") + "]"
		}
		for range r.Intn(4) {
			parts = append(parts, `"k" :`+value(deep-1))
		}
		return "{ " + strings.Join(parts, ",") + "}"
	}
	var in, want []string
	for range 300 {
		s := value(4)
		in = append(in, s)
		for _, indent := range []string{"  ", "\t", ""} {
			var out bytes.Buffer
			if err := json.Indent(&out, []byte(s), "", indent); err != nil {
				t.Fatal(err)
			}
			want = append(want, out.String()+"\n")
		}
	}
	alike(t, lined, []byte(strings.Join(in, "\n")), []byte(strings.TrimSuffix(strings.Join(want, ""), "\n")))
}

const changes = `use std.regexp
use std.strings

fn swapped(groups: List[Bytes]) -> Bytes:
    if len(groups) < 3:
        return "?"
    return f"{groups[2]}<{groups[0]}>{groups[1]}"

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    match regexp.compile("(a+)|(b)c*|x*"):
        case None:
            pass
        case Some(e):
            for line in strings.split(s, '\n'):
                if len(line) < 1000:
                    out.append(e.replaceBy(line, swapped))
                out.push('\n')
    return out
`

func TestMatchesChangeAsInGo(t *testing.T) {
	r := rand.New(rand.NewSource(4))
	x := regexp.MustCompile("(a+)|(b)c*|x*")
	var in, want []string
	for range 2000 {
		var s string
		for range r.Intn(12) {
			s += string("abcxyé"[r.Intn(5)])
		}
		in = append(in, s)
		want = append(want, x.ReplaceAllStringFunc(s, func(whole string) string {
			// The match alone has the same groups here, because nothing looks around.
			m := x.FindStringSubmatch(whole)
			return m[2] + "<" + m[0] + ">" + m[1]
		})+"\n")
	}
	alike(t, changes, []byte(strings.Join(in, "\n")), []byte(strings.TrimSuffix(strings.Join(want, ""), "\n")))
}

const finely = `use std.strconv
use std.strings
use std.time

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    for line in strings.split(s, '\n'):
        match strconv.parseInt(line, 10):
            case Ok(us):
                text = time.formatDurationMicros(us)
                out.append(text)
                back = time.parseDurationMicros(text)
                if back != Some(us) and -9007199254740992000 <= us <= 9007199254740992000:
                    out.append(" does not come back")
                if -62135510400000000 <= us < 253402214400000000:
                    out.push(' ')
                    out.append(time.formatRfc3339Micros(us, 90))
            case Err(_):
                match time.parseDurationMicros(line):
                    case Some(us):
                        out.append(strconv.intText(us))
                    case None:
                        out.append("none")
        out.push('\n')
    before = time.nowMicros()
    begun = time.ticksMicros()
    _ = time.sleep(20)
    passed = time.ticksMicros() - begun
    if passed < 20000 or passed > 10000000:
        out.append("the ticks are wrong")
    if time.nowMicros() - before < 15000 or time.now() - before // 1000 > 10000:
        out.append("the clock is wrong")
    return out
`

func TestMicrosecondsAreThoseOfGo(t *testing.T) {
	r := rand.New(rand.NewSource(5))
	numbers := []int64{0, 1, -1, 999, 1000, 1001, 1500, 999999, 1000000, 1000001, 60000000, 60000001, 3600000000, 3600000001, -90500100, 1798273800123456, -9223372036854775}
	for range 2000 {
		numbers = append(numbers, (r.Int63()>>r.Intn(62))/1000*[]int64{1, 1, 10, 100, 1000}[r.Intn(5)]/1000*[]int64{1, -1}[r.Intn(2)])
	}
	var in, want []string
	place := time.FixedZone("", 90*60)
	for _, us := range numbers {
		in = append(in, fmt.Sprint(us))
		line := (time.Duration(us) * time.Microsecond).String()
		if at := time.UnixMicro(us).In(place); us >= -62135510400000000 && us < 253402214400000000 {
			layout := "2006-01-02T15:04:05Z07:00"
			if us%1000000 != 0 {
				layout = "2006-01-02T15:04:05.000Z07:00"
			}
			if us%1000 != 0 {
				layout = "2006-01-02T15:04:05.000000Z07:00"
			}
			line += " " + at.Format(layout)
		}
		want = append(want, line)
	}
	for _, s := range []string{"1us", "1µs", "-3.5us", "1h2us", "1u", "1µ", "µs", "1.9999999us", "2562047h47m16.854775807s", "1h1m1s1ms1us", "1ns", ""} {
		in = append(in, s)
		d, err := time.ParseDuration(s)
		if err != nil || s == "1ns" { // a nanosecond is no unit of the library
			want = append(want, "none")
		} else {
			want = append(want, fmt.Sprint(d.Microseconds()))
		}
	}
	alike(t, finely, []byte(strings.Join(in, "\n")), []byte(strings.Join(want, "\n")))
}

const inside = `use std.errors
use std.io.fs
use std.os

fn said[T](mut out: Bytes, name: Bytes, r: Result[T, errors.Problem]):
    ensure true
    out.append(name)
    out.append(": ")
    match r:
        case Ok(_):
            out.append("done")
        case Err(why):
            out.append(errors.text(why))
    out.push('\n')

fn allOf(mut out: Bytes, dir: Bytes) -> Result[Void, errors.Problem]:
    ensure true
    root = try os.root(dir)
    try root.makeDirectory("new")
    file = try root.create("new/file")
    try file.write("inside")
    out.append(try root.read("new/file"))
    out.push('\n')
    try root.rename("new/file", "new/other")
    again = try root.openEnd("new/other")
    try again.write(" and more")
    out.append(try root.read("new/other"))
    out.push('\n')
    for e in try root.list("."):
        out.append(e.name)
        out.push(' ')
    out.push('\n')
    about = try root.info("way")
    if about.kind is Link:
        out.append("a link\n")
    for path in ["../secret", "/etc/hosts", "new/../../secret", "way/secret", "straight", "", "none"]:
        out.append(path)
        read = root.read(path)
        said(mut out, "", read)
        made = root.create(path)
        if path != "none":
            said(mut out, " create", made)
        listed = root.list(path)
        said(mut out, " list", listed)
        gone = root.remove(path)
        if path != "straight":
            said(mut out, " remove", gone)
    twice = root.createNew("new/other")
    said(mut out, "twice", twice)
    full = root.remove("new")
    said(mut out, "full", full)
    try root.remove("new/other")
    try root.remove("new")
    owner = try os.ownerOf(dir)
    try os.setOwner(dir, owner)
    none = os.ownerOf("no such file")
    said(mut out, "none", none)
    nowhere = os.root("no such directory")
    said(mut out, "nowhere", nowhere)
    for place in [os.cacheDirectory(), os.settingsDirectory()]:
        match place:
            case Some(path):
                out.append(path)
            case None:
                out.append("nowhere")
        out.push('\n')
    return Ok

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    done = allOf(mut out, s)
    said(mut out, "all", done)
    return out
`

// What Go's os.Root lets nobody do, ours does not either. Ours follows no link at
// all, also none that stays inside.
func TestRootLetsNobodyOut(t *testing.T) {
	above := t.TempDir()
	dir := filepath.Join(above, "root")
	secret := filepath.Join(above, "secret")
	for _, err := range []error{
		os.Mkdir(dir, 0o755),
		os.WriteFile(secret, []byte("secret"), 0o644),
		os.Symlink("..", filepath.Join(dir, "way")),
		os.Symlink("../secret", filepath.Join(dir, "straight")),
	} {
		if err != nil {
			t.Fatal(err)
		}
	}
	in := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(in, []byte(dir), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Setenv("XDG_CONFIG_HOME", "")
	t.Setenv("XDG_CACHE_HOME", "relative")
	out, err := output(t, program(t, inside, "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "f"), in)
	if err != nil {
		t.Fatal(err, out)
	}
	if after, err := os.ReadFile(secret); err != nil || string(after) != "secret" {
		t.Errorf("the file above the root is %q, %v", after, err)
	}
	if strings.Contains(out, "secret: done") || strings.Contains(out, "straight: done") || strings.Contains(out, "create: done") || !strings.HasSuffix(out, "all: done\n") {
		t.Error("somebody came out")
	}
	cache, _ := os.UserCacheDir()
	t.Setenv("XDG_CACHE_HOME", "")
	if other, err := os.UserCacheDir(); err == nil {
		cache = other
	}
	settings, _ := os.UserConfigDir()
	if !strings.Contains(out, "\n"+cache+"\n"+settings+"\n") {
		t.Errorf("not the directories %s and %s", cache, settings)
	}
}
