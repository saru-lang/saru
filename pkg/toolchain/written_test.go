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
