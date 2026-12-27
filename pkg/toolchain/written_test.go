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
    out.append(f"{time.format(m, "é2006漢Jan 😀2")} {time.monthName(5)} {time.weekdayName(0)}\n")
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
	const code = `use std::net::dns
use std::net::mail
use std::net::netip
use std::net::url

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
    return out
`
	runsAlike(t, spec, code, "a%20b%FF%C3%A9 true true\n"+
		"http://h:80/é/x http://h:80/x?q#f http://h:80é/ü?q http://h:80/a/ http://h:80é/ü \n"+
		"=?utf-8?q?Zo=C3=AB?= <z@x.y>\n\"a \\\"b\\\"\\\\\" <\"é \\\"ü@ö\"@x.y>\n<>\n"+
		"192.0.2.1 2001:db8::ab ::ffff:192.0.2.1 1.2.0.192.in-addr.arpa\n")
}
