package toolchain

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/std"
)

// inGo has what Go writes for each piece of a layout.
var inGo = map[string]func(time.Time) string{
	"%-H": func(at time.Time) string { return fmt.Sprint(at.Hour()) },
	"%%":  func(time.Time) string { return "%" },
	"%.f": func(at time.Time) string {
		for digits := range 3 {
			if s := at.Format("." + strings.Repeat("000", digits)); digits == 0 && at.Nanosecond() == 0 {
				return ""
			} else if digits > 0 && strings.TrimRight(at.Format(".000000000"), "0") == strings.TrimRight(s, "0") {
				return s
			}
		}
		return at.Format(".000000000")
	},
	"%3f": func(at time.Time) string { return at.Format(".000")[1:] },
	"%6f": func(at time.Time) string { return at.Format(".000000")[1:] },
	"%9f": func(at time.Time) string { return at.Format(".000000000")[1:] },
}

func init() {
	for piece, layout := range map[string]string{
		"%Y": "2006", "%y": "06", "%B": "January", "%b": "Jan", "%m": "01", "%-m": "1", "%d": "02", "%e": "_2", "%-d": "2", "%j": "002",
		"%A": "Monday", "%a": "Mon", "%H": "15", "%I": "03", "%-I": "3", "%M": "04", "%-M": "4", "%S": "05", "%-S": "5",
		"%p": "PM", "%P": "pm", "%:Z": "Z07:00", "%:z": "-07:00", "%z": "-0700",
	} {
		inGo[piece] = func(at time.Time) string { return at.Format(layout) }
	}
}

const layoutsCode = `use std::strconv
use std::strings
use std::time

# A line has seconds, nanoseconds, minutes of an offset and a layout.
impl f(s: bytes) -> bytes:
    mut out: bytes = []
    for line in strings.split(s, '\n'):
        out.append(one(line))
        out.push('\n')
    return out

fn number(s: bytes) -> int:
    match strconv.parseInt(s, 10):
        case Ok(n):
            return n
        case Err(_):
            return 0

# The interpreter cannot see whether bytes are text, but letters of ASCII are.
fn textOf(b: bytes) -> Option[string]:
    mut out: string = ""
    for c in b:
        if c >= 0x80:
            return string.of(b.clone())
        out.push(try char.of(c))
    return Some(out)

fn one(line: bytes) -> bytes:
    words = strings.split(line, '\t')
    if len(words) != 4:
        return "no line"
    nanos = number(words[1])
    offset = time.minute.times(number(words[2]))
    if not time.isOffset(offset):
        return "no offset"
    m = time.moment(time.ofUnix(number(words[0]), time.second).plus(time.nanosecond.times(nanos)), offset)
    layout = textOf(words[3])
    if layout is None or not time.isLayout(layout.value):
        return "no layout"
    text = m.format(layout.value)
    mut out: bytes = []
    out.append(text)
    match time.parse(text, layout.value):
        case Some(back):
            out.push('\t')
            out.append(back.format(time.rfc3339))
        case None:
            out.append("\tnone")
    return out
`

// What a layout writes is what Go writes piece by piece, and comes back, for moments
// in all years and at all offsets.
//
// [spec: time/layouts]
func TestLayoutsWriteWhatGoWrites(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewSource(160))
	pick := func(from ...string) string { return from[r.Intn(len(from))] }
	var pieces []string
	for p := range inGo {
		pieces = append(pieces, p)
	}
	first, last := time.Date(1, 1, 3, 0, 0, 0, 0, time.UTC).Unix(), time.Date(9999, 12, 29, 0, 0, 0, 0, time.UTC).Unix()
	var in, want []string
	for i := range 6000 {
		at := first + r.Int63n(last-first)
		if i%3 == 0 {
			at = first + r.Int63n(999*365*86400) // a year of up to three digits
		}
		offset := 0
		if i%4 != 0 {
			offset = r.Intn(2*1439+1) - 1439
		}
		if i%5 == 0 { // noon, midnight and what is next to them, where the clock is
			at = at - (at%43200+43200)%43200 + int64(r.Intn(3)-1) - int64(offset)*60
		}
		nanos := []int{0, 250000000, 1000, 999999999, r.Intn(1000) * 1000000, r.Intn(1000000) * 1000, r.Intn(1000000000)}[r.Intn(7)]
		var layout []string
		back := ""
		whole := i%2 == 0
		if whole { // says all there is to know
			fraction, zone := pick("", ".%3f", ".%6f", ".%9f", "%.f"), pick("", " %z", " %:z", "%:Z")
			layout = []string{pick("", "%A ", "%a, "), pick("%Y-%m-%d", "%-d. %B %Y", "%b %e %Y", "%Y/%j", "%-m/%-d/%Y"), pick(" ", "T", " à 100%% ", "漢"),
				pick("%H:%M:%S", "%-H:%-M:%-S", "%I:%M:%S", "%-I %-M %-S") + fraction}
			if strings.Contains(layout[3], "I") {
				layout = append(layout, pick("%p", "%P"))
			}
			layout = append(layout, zone)
			seconds, unit := at, map[string]int{"": 1000000000, ".%3f": 1000000, ".%6f": 1000}[fraction]
			if unit == 0 {
				unit = 1
			}
			kept := offset
			if zone == "" {
				seconds, kept = at+int64(offset)*60, 0
			}
			back = goWrites("%Y-%m-%dT%H:%M:%S%.f%:Z", time.Unix(seconds, int64(nanos-nanos%unit)).In(time.FixedZone("", kept*60)))
		} else {
			for range 1 + r.Intn(8) {
				layout = append(layout, pieces[r.Intn(len(pieces))], pick("", "", " ", "2006", "-", "Jan", "é", "f", "Z", ":"))
			}
		}
		text := strings.Join(layout, "")
		moment := time.Unix(at, int64(nanos)).In(time.FixedZone("", offset*60))
		in = append(in, fmt.Sprintf("%d\t%d\t%d\t%s", at, nanos, offset, text))
		want = append(want, goWrites(text, moment)+"\t"+back)
	}
	for _, wrong := range []string{"", "%", "%Y%", "%Q", "%-", "%-Y", "%:", "%:f", "%.3f", "%2f", "%3", "%f", "100%", "2006-01-02", "YYYY-MM-DD", "é", "%é", "%-é", "%%%"} {
		in, want = append(in, "0\t0\t0\t"+wrong), append(want, "no layout")
	}
	same := func(how string, i int, got string) bool {
		w := want[i]
		if i < 6000 && i%2 == 1 {
			got = got[:strings.LastIndex(got, "\t")+1]
		}
		if got != w {
			t.Errorf("%s, %q gives %q, not %q", how, in[i], got, w)
		}
		return got == w
	}
	eachLine(t, layoutsCode, in, func(i int) bool {
		// It has no code for what tests a text and for what writes a number without zeros.
		return (i <= 900 || i >= 6000) && !strings.Contains(in[i], "%-") && !strings.Contains(in[i], "%e") &&
			!strings.ContainsFunc(in[i], func(c rune) bool { return c >= 0x80 })
	}, same)
}

// eachLine gives the lines to a program and some of them to the interpreter, and each
// line of what comes out to same, until that is wrong.
func eachLine(t *testing.T, code string, in []string, some func(int) bool, same func(how string, i int, got string) bool) {
	t.Helper()
	const spec = "fn f(s: bytes) -> bytes:\n    ensure true\n"
	name := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(name, []byte(strings.Join(in, "\n")), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, program(t, code, spec, "f"), name)
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimRight(out, "\n"), "\n")
	if len(lines) != len(in) {
		t.Fatalf("%d lines, not %d", len(lines), len(in))
	}
	for i, line := range lines {
		if !same("compiled", i, line) {
			break
		}
	}
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": spec, "a.sa": code}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	for i, line := range in {
		if !some(i) {
			continue
		}
		v, err := interp.Run(prog, prog.Fn("f"), []*interp.Value{interp.TextValue(line)})
		if err != nil {
			t.Fatal(err)
		}
		if got, _ := v.Bytes(); !same("interpreted", i, strings.TrimSuffix(got, "\n")) {
			break
		}
	}
}

// goWrites goes through a layout as the library does and lets Go write each piece.
func goWrites(layout string, at time.Time) string {
	var b strings.Builder
	for i := 0; i < len(layout); {
		n := 1
		for ; layout[i] == '%' && inGo[layout[i:i+n]] == nil; n++ {
		}
		if f := inGo[layout[i:i+n]]; f != nil {
			b.WriteString(f(at))
		} else {
			b.WriteByte(layout[i])
		}
		i += n
	}
	return b.String()
}

// What others write by RFC 3339 is read whether the layout is the constant or one that
// has the same pieces, and as Go reads it.
//
// [spec: time/rfc3339]
func TestTextsOfOthersAreRead(t *testing.T) {
	t.Parallel()
	const day = "2026-12-23T19:04:05"
	list := []string{day + "Z", day + ".5Z", day + ".25+08:00", day + ".123456789-03:30", day + ".1234567899Z", day + ".000+00:00", day + "-00:00", day + "+23:59",
		day, day + ".Z", day + "z", day + "+0800", day + "+08:0", day + "+08:99", day + ".5", day + "Z ", " " + day + "Z", "2026-02-29T00:00:00Z", "2024-02-29T00:00:00Z",
		"2026-12-23T24:00:00Z", "2026-12-23T12:60:00Z", "2026-12-23 19:04:05Z", "0001-01-01T00:00:00Z", "0999-06-07T08:09:10.001+01:00", ""}
	var want []string
	for _, s := range list {
		if at, err := time.Parse(time.RFC3339, s); err != nil {
			want = append(want, "none none")
		} else {
			one := at.In(time.UTC).Format("2006-01-02T15:04:05")
			if at.Nanosecond() != 0 {
				one += inGo["%.f"](at)
			}
			want = append(want, one+"Z "+one+"Z")
		}
	}
	eachLine(t, `use std::strings
use std::time

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    for line in strings.split(s, '\n'):
        out.append(read(line, time.rfc3339))
        out.push(' ')
        mut more: bytes = "at "
        more.append(line)
        out.append(read(more, "at " + time.rfc3339))
        out.push('\n')
    return out

fn read(s: bytes, layout: string) -> string:
    if not time.isLayout(layout):
        return "no layout"
    match time.parse(s, layout):
        case Some(m):
            return time.timeOf(m).text()
        case None:
            return "none"
`, list, func(int) bool { return true }, func(how string, i int, got string) bool {
		if got != want[i] {
			t.Errorf("%s, %q gives %q, not %q", how, list[i], got, want[i])
		}
		return true
	})
}

// A layout that is wrong is refused where it stands, without a proof, and the message
// has the layout and says how one looks.
//
// [spec: time/wrong-layout]
func TestWrongLayoutsAreRefused(t *testing.T) {
	t.Parallel()
	use := func(layout string) map[string]string {
		return map[string]string{"spec.sa": "use std::time\n\nfn show(t: time.Time) -> string:\n    ensure true\n\nfn read(s: bytes) -> bool:\n    ensure true\n\nconst ours = \"%d. %B %Y à %H.%M\"\n",
			"a.sa": "impl show(t: time.Time) -> string:\n    return time.moment(t, time.zero).format(" + layout + ")\n\nimpl read(s: bytes) -> bool:\n    return time.parse(s, " + layout + ") is Some\n"}
	}
	for _, right := range []string{`"%Y-%m-%d"`, `"100%% on %A"`, "ours", "time.rfc3339", "time.dateTime", "time.dateOnly", "time.timeOnly"} {
		accepted(t, use(right))
	}
	for _, wrong := range []string{`"%Y-%Q"`, `"2006-01-02"`, `"YYYY-MM-DD"`, `"%Y %"`} {
		r := check(t, use(wrong))
		if len(r.Diagnostics) == 0 {
			t.Errorf("%s is accepted", wrong)
			continue
		}
		if d := r.Diagnostics[0]; d.Code != "unproved" || d.Goal != "time.isLayout("+wrong+")" || !strings.Contains(d.Note, "2006-01-02 or YYYY-MM-DD is written %Y-%m-%d") {
			t.Errorf("%s is told %s, %s, %s", wrong, d, d.Goal, d.Note)
		}
	}
}
