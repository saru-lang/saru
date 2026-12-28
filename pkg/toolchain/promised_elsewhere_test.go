package toolchain

import (
	"strings"
	"testing"
)

// A function of the library whose promise says its answer can stand in a promise of
// another package, and a proof there takes from it what it needs.
func TestLibraryInPromisesOfOthers(t *testing.T) {
	t.Parallel()
	for name, files := range map[string]map[string]string{
		"std::time": {"spec.sa": `use std::time

fn weekText(date: time.Date) -> string:
    require date.isValid()
    return f"{date.isoWeek().year}-W{date.isoWeek().number}"

law weekIsWritten():
    ensure weekText(time.Date(2021, 1, 3)) == "2020-W53"

law weekIsNear(date: time.Date):
    require date.isValid()
    ensure 1 <= date.isoWeek().number <= 53 and date.isoWeek().year <= date.year + 1

fn dayAt(seconds: int) -> time.Date:
    require 0 <= seconds < 253402300800
    return time.Date.fromDayNumber(seconds // 86400)

law dayKeepsItsNumber(seconds: int):
    require 0 <= seconds < 253402300800
    ensure dayAt(seconds).isValid() and dayAt(seconds).toDayNumber() == seconds // 86400

law daysAreThoseOfTheCalendar():
    ensure dayAt(1425599507) == time.Date(2015, 3, 5)

fn nextMonth(date: time.Date) -> time.Date:
    require date.isValid() and date.year < 9999
    return date.add(0, 1, 0)

law monthsRunOver():
    ensure nextMonth(time.Date(2023, 1, 31)) == time.Date(2023, 3, 3)
`},
		"std::math::big": {"spec.sa": `use std::math::big

fn half(n: int) -> big.Fraction:
    return big.Fraction.new(n, 2)

law halfIsLowest():
    ensure half(6) == big.Fraction(3, 1) and half(3) == big.Fraction(3, 2)

fn areCoprime(a: int, b: int) -> bool:
    return big.gcdOf(big.magnitude(a), big.magnitude(b)) == 1

law numbersHaveFactors():
    ensure areCoprime(-9, 4) and not areCoprime(6, 4)

fn rounded(whole: int) -> big.Float:
    return big.Float.new(whole, 0, 4)

law fourBitsAreKept():
    ensure rounded(33) == big.Float(1, 5, 4)
`},
		"std::encoding::xml": {"spec.sa": `use std::encoding::xml

fn top(document: List[xml.Node]) -> xml.Node:
    require xml.isDocument(document)
    return xml.root(document)

law topIsElement(document: List[xml.Node]):
    require xml.isDocument(document)
    ensure top(document) is xml.Element
`},
		"std::net::http::cookie": {"spec.sa": `use std::net::http::cookie

fn isRegistered(names: cookie.Suffixes, host: bytes) -> bool:
    return not names.has(host)

law suffixesAreRead():
    ensure isRegistered(cookie.Suffixes(["com"]), "a.com")
        and not isRegistered(cookie.Suffixes(["com"]), "com")
`},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			for line := range strings.Lines(files["spec.sa"]) {
				if law, ok := strings.CutPrefix(line, "law "); ok {
					files["a.sa"] += "proof " + law + "    pass\n\n"
				}
			}
			if r := check(t, files); !r.OK {
				t.Errorf("not proved: %v", r.Diagnostics)
			}
		})
	}
}
