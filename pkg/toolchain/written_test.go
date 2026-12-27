package toolchain

import "testing"

// What the library writes for people is text, whatever stands in it.
//
// [spec: strings/written-for-people]
// [spec: strings/in-the-library]
func TestWhatIsWrittenIsText(t *testing.T) {
	t.Parallel()
	const spec = `use std::uuid

fn run(n: int) -> bytes:
    require n == 7
    ensure true

law comesBack(id: bytes):
    require len(id) == 16 and all(0 <= b < 256 for b in id)
    ensure uuid.parse(uuid.format(id)) == Some(id)
`
	const code = `use std::flag
use std::fmt
use std::html
use std::regexp
use std::text::tabwriter
use std::time

proof comesBack(id: bytes):
    uuid.comesBack(id)

impl run(n: int) -> bytes:
    mut out: string = ""
    out.append(f"{fmt.padLeft("é", 3, '漢')} {fmt.padRight("é", 3, '.')} {fmt.padLeft("abc", 2, ' ')}\n")
    parts: List[view string] = ["ü", "%s"]
    out.append(f"{fmt.sprintf("é%s%%漢%x%s%", parts)}\n")
    rows: List[List[string]] = [["é", "b"], ["漢字", "d"]]
    out.append(tabwriter.write(rows, 1))
    out.append(f"{regexp.quote("é.漢")} {html.escape("é<漢")} {html.unescape("&eacute;é&#28450;&lt")}\n")
    m = time.moment(time.epoch, time.zero)
    out.append(f"{m.format("é%Y漢%b 😀%-d")} {time.monthName(5)} {time.weekdayName(0)}\n")
    bad: bytes = "\xff"
    flags = [flag.Flag("name", bad, false, "wér"), flag.Flag(bad, "", true, "")]
    out.append(flag.usage(flags))
    out.append(f"{flag.text(flag.Unheard(bad))}\n")
    return out
`
	runsAlike(t, spec, code, "漢漢é é.. abc\néü%漢%x%s%\né  b\n漢字 d\né\\.漢 é&lt;漢 éé漢<\né1970漢Jan 😀1 May Sunday\n"+
		"  -name VALUE  wér (\"\\xff\")\n  -\"\\xff\"      \nthere is no option -\"\\xff\"\n")
}

// So is what the modules of std::net write, also of parts that were never parsed.
//
// [spec: strings/in-the-library]
func TestAddressesAreText(t *testing.T) {
	t.Parallel()
	const spec = `fn run(n: int) -> bytes:
    require n == 7
    ensure true
`
	const code = `use std::errors
use std::net
use std::net::dns
use std::net::mail
use std::net::netip
use std::net::smtp
use std::net::textproto
use std::net::url
use std::strconv

impl run(n: int) -> bytes:
    mut out: string = ""
    raw: bytes = "a b\xffé"
    coded = url.encode(raw)
    out.append(f"{coded} {url.decode(coded, false) == raw} {string.of(url.decode("%FF", false)) is None}\n")
    base = url.Url("http", "", "h", Some(80), "é/ü", "", "")
    for ref in ["x", "../x?q#f", "?q", "/a/./b/..", ""]:
        match url.resolve(base, ref):
            case Some(u) if u.port is None or 0 <= u.port.value < 65536:
                out.append(f"{url.format(u)} ")
            case _:
                out.append("none ")
    out.append("\n")
    for a in [mail.Address("Zoë", "z@x.y"), mail.Address("a \"b\"\\", "é \"ü@ö@x.y"), mail.Address("", "")]:
        out.append(f"{mail.format(a)}\n")
    four: bytes = [192, 0, 2, 1]
    six: bytes = [32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171]
    mixed: bytes = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 192, 0, 2, 1]
    out.append(f"{netip.format(four)} {netip.format(six)} {netip.format(mixed)} {dns.nameOf(four)}\n")
    out.append(f"{net.Addr(four, 80).text()} {net.Addr(six, 65535).text()} ({net.Addr("", 1).text()})\n")
    match textproto.read("X-Own: \xff\r\n\r\n", 0):
        case Ok(head):
            for h in head.headers:
                out.append(f"{h.name} {h.name.toLower()} {strconv.quote(h.value)}\n")
        case Err(_):
            pass
    said: bytes = "no \xff\r\nbox"
    out.append(f"{smtp.text(smtp.Refused(550, said))}, {smtp.text(smtp.Lost(errors.Cut))}\n")
    return out
`
	runsAlike(t, spec, code, "a%20b%FF%C3%A9 true true\n"+
		"http://h:80/é/x http://h:80/x?q#f http://h:80é/ü?q http://h:80/a/ http://h:80é/ü \n"+
		"=?utf-8?q?Zo=C3=AB?= <z@x.y>\n\"a \\\"b\\\"\\\\\" <\"é \\\"ü@ö\"@x.y>\n<>\n"+
		"192.0.2.1 2001:db8::ab ::ffff:192.0.2.1 1.2.0.192.in-addr.arpa\n"+
		"192.0.2.1:80 [2001:db8::ab]:65535 ()\nX-Own x-own \"\\xff\"\n"+
		"the server says 550 \"no \\xff\\r\\nbox\", it ended too early\n")
}

// Bytes that are no UTF-8 cannot come from a template or a search, because neither
// takes them. A template says where they stand.
//
// [spec: strings/written-for-people]
// [spec: strings/in-the-library]
func TestTemplatesAndSearchesGiveText(t *testing.T) {
	t.Parallel()
	const spec = `use std::log::slog
use std::time

fn run(n: int) -> bytes:
    require n == 7
    ensure true

fn told(at: time.Moment, name: string) -> string:
    require time.isMoment(at)
    return slog.line(slog.Plain, at, slog.Info, name, [slog.text(name.clone(), name.clone())])
`
	const code = `use std::encoding::json
use std::html::template as pages
use std::regexp
use std::text::template

fn filled(source: bytes, name: string) -> string:
    ensure true
    match template.read("é", source):
        case Err(why): return f"wrong at {why.at}"
        case Ok(ts):
            match template.run(ts, "é", json.Object([json.Member("é", json.Text(name.clone()))])):
                case Ok(text): return text
                case Err(template.NoVariable(variable)): return f"no {variable}"
                case Err(template.BadCall(called)): return f"bad {called}"
                case Err(_): return "another"

fn page(source: bytes, name: string) -> string:
    ensure true
    match pages.read("é", source):
        case Err(pages.Unsafe(where)): return f"unsafe {where}"
        case Err(_): return "wrong"
        case Ok(ts):
            match pages.run(ts, "é", json.Text(name.clone())):
                case Ok(text): return text
                case Err(_): return "another"

fn around(groups: List[string]) -> string:
    if len(groups) < 3:
        return "?"
    return f"<{groups[0]}{groups[1]}{groups[2]}>"

impl run(n: int) -> bytes:
    mut out: string = ""
    sources: List[bytes] = [
        "é{{.é}}{{printf \"%4s|%-3s|%s漢\" .é \"é\" .é}}",
        "{{jstext .é}} {{json .é}} {{link .é}} {{urlquery .é}} {{bare .é}} {{quoted .é}}",
        "{{slice .é 0 1}}",
        "{{$é}}",
        "ab{{.é}}\xff",
        "ab{{.\xff}}",
        "ab{{\"\\xff\"}}",
        "ab{{$\xff := 1}}",
        "ab{{define \"\xff\"}}{{end}}",
        "ab{{/* \xff */}}"
    ]
    for source in sources:
        out.append(f"{filled(source, "ü<")}\n")
    out.append(f"{page("<b title=\"é{{.}}\">{{.}}漢</b>", "ü<")} {page("<{{.}}>", "a")}\n")
    match regexp.compile("(é|x)+(.)"):
        case None: pass
        case Some(e):
            text = "aéé漢b漢x😀c"
            out.append(f"{e.replace(text, "[$1ü$2$$]")} {e.replaceBy(text, around)}\n")
            out.append(f"{string.join(e.split(text), "|")}\n")
    return f"{out}{told(time.moment(time.epoch, time.zero), "é =")}"
`
	runsAlike(t, spec, code, "éü<  ü<|é  |ü<漢\n"+
		`ü\u003C "ü\u003c" %C3%BC%3C %C3%BC%3C ü&#x3C; "ü&lt;"`+"\n"+
		"bad slice\nno $é\nwrong at 9\nwrong at 5\nwrong at 4\nwrong at 4\nwrong at 11\nab\n"+
		"<b title=\"éü&lt;\">ü&lt;漢</b> unsafe é\n"+
		"a[éü漢$]b漢[xü😀$]c a<éé漢é漢>b漢<x😀x😀>c\na|b漢|c\n"+
		"time=1970-01-01T00:00:00Z level=INFO msg=\"é =\" \"é =\"=\"é =\"\n")
}
