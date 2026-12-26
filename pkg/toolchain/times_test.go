package toolchain

import (
	"testing"
)

// What people write every day about moments and lengths of time is proved without a
// word about how large a number may be.
func TestEverydayTimes(t *testing.T) {
	t.Parallel()
	const spec = `use std::time

type Entry(value: bytes, until: time.Time)

const patience = 1500 * time.millisecond

fn isFresh(e: Entry, now: time.Time) -> bool:
    return now < e.until

law later(t: time.Time):
    require time.isTime(t) and t < time.last
    ensure t < t + patience

law back(t: time.Time, d: time.Duration):
    require time.isTime(t) and time.isInReach(t.total() + d.nanos) and -time.longest <= d <= time.longest
    ensure (t + d) - t == d

law order(a: time.Duration, b: time.Duration):
    ensure a <= b or b <= a
    ensure a < b implies not b <= a

law sizes():
    ensure patience == time.second + 500 * time.millisecond
    ensure 24 * time.hour == time.day and time.minute // time.second == 60

law texts(t: time.Time, d: time.Duration):
    require time.isTime(t) and time.isDuration(d)
    ensure time.parseTime(time.formatTime(t)) == Some(t)
    ensure time.parseDuration(time.formatDuration(d)) == Some(d)
`
	const code = `use std::cmp
use std::errors
use std::time

proof later(t: time.Time):
    time.laterByMore(t, patience)

proof back(t: time.Time, d: time.Duration):
    time.thereAndBack(t, d)

proof order(a: time.Duration, b: time.Duration):
    pass

proof sizes():
    pass

proof texts(t: time.Time, d: time.Duration):
    time.timeComesBack(t)
    time.durationComesBack(d)

fn kept(take value: bytes) -> Entry:
    return Entry(value, time.now() + 5 * time.second)

fn age(since: time.Time) -> int:
    return (time.now() - since) // time.day

fn retried(tries: int, inbox: Receiver[int]) -> Result[int, errors.Problem]:
    mut pause = 100 * time.millisecond
    until = time.ticks() + time.minute
    for _ in range(tries):
        match inbox.receive(pause):
            case Ok(x):
                return Ok(x)
            case Err(_):
                pass
        if until - time.ticks() <= time.zero:
            break
        try time.sleep(pause)
        pause = cmp.min(2 * pause, 30 * time.second)
    return Err(errors.TimedOut)

fn each(rounds: int) -> time.Duration:
    require 0 < rounds
    began = time.ticks()
    return (time.ticks() - began) // rounds
`
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": code}); !r.OK {
		t.Error(r.Diagnostics)
	}
}

// A moment, a length of time and a number are three things.
func TestTimesAndLengthsAreApart(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, code, says string }{
		{"a moment and a number", "fn f() -> time.Time:\n    return time.now() + 5\n", "to the right of time.Time, + takes time.Duration"},
		{"two moments", "fn f() -> time.Time:\n    return time.now() + time.now()\n", "to the right of time.Time, + takes time.Duration"},
		{"the time and the clock that measures", "fn f() -> bool:\n    return time.ticks() < time.now()\n", "found time.Time"},
		{"a deadline from the clock that measures", "fn f(mut c: net.Conn):\n    c.setDeadline(time.ticks() + time.second)\n", "expected time.Time, found time.Duration"},
		{"a limit as a number", "fn f(mut c: net.Conn):\n    c.setTimeout(5000)\n", "expected time.Duration, found int"},
		{"a pause as a number", "fn f():\n    _ = time.sleep(5)\n", "expected time.Duration, found int"},
		{"a number as a length", "fn f() -> time.Duration:\n    return 5\n", "expected time.Duration, found int"},
		{"a length as a number", "fn f() -> int:\n    return time.second\n", "expected int, found time.Duration"},
	} {
		t.Run(c.name, func(t *testing.T) {
			settles(t, map[string]string{"a.sa": "use std::net\nuse std::time\n" + c.code}, "type", c.says)
		})
	}
}

// Sums and products stop at the ends, on every way to run a program.
func TestTimesAtTheirEnds(t *testing.T) {
	runsAlike(t, codedRun, `use std::time

impl run(n: int) -> bytes:
    mut out: bytes = []
    long = n * time.longest
    for d in [long + time.second, -long - time.second, 3 * long, long - long, -long + long, long // 2, 7 * time.second // 2]:
        out.append(time.formatDuration(d))
        out.push('\n')
    for t in [time.last + time.nanosecond, time.first - time.nanosecond, time.epoch + long, time.epoch - time.nanosecond]:
        out.append(time.formatTime(t))
        out.push('\n')
    out.append(time.formatDuration(time.last - time.first))
    out.append(f" {time.unix(time.epoch - time.nanosecond, time.second)} {-1 * time.millisecond // time.second}")
    return out
`, `2562047h47m16.854775807s
-2562047h47m16.854775807s
2562047h47m16.854775807s
0s
0s
1281023h53m38.427387903s
3.5s
9999-12-31T23:59:59.999999999Z
0001-01-01T00:00:00Z
2262-04-11T23:47:16.854775807Z
1969-12-31T23:59:59.999999999Z
2562047h47m16.854775807s -1 -1`)
}

// The formats of the library know both types.
func TestTimesInFormats(t *testing.T) {
	runsAlike(t, codedRun, `use std::encoding::json
use std::encoding::xml
use std::fmt
use std::time

type Visit(at: time.Time, took: time.Duration, until: Option[time.Time], pauses: List[time.Duration]) implements json.Coded, xml.Coded, fmt.Shown

impl run(n: int) -> bytes:
    at = time.ofUnix(1790000000123456, time.microsecond) + 789 * time.nanosecond
    v = Visit(at, 1500 * time.millisecond, None, [time.minute, n * time.microsecond])
    mut out = json.encode(v)
    out.push('\n')
    match json.decode[Visit](out[:len(out) - 1]):
        case Ok(w):
            out.append("same" if w == v else "another")
        case Err(why):
            out.append(json.shown(why))
    out.push('\n')
    out.append(fmt.show(v))
    for text in [
            "{\"at\": \"2026-02-30T00:00:00Z\", \"took\": \"1s\", \"pauses\": []}",
            "{\"at\": \"2026-02-03T04:05:06+01:00\", \"took\": 5, \"pauses\": []}",
            "{\"at\": \"2026-02-03T04:05:06+01:00\", \"took\": \"1h\", \"pauses\": []}",
        ]:
        out.push('\n')
        match json.decode[Visit](text):
            case Ok(w):
                out.append(json.encode(w))
            case Err(why):
                out.append(json.shown(why))
    return out
`, `{"at":"2026-09-21T14:13:20.123456789Z","took":"1.5s","pauses":["1m0s","7µs"]}
same
Visit(at: 2026-09-21T14:13:20.123456789Z, took: 1.5s, until: None, pauses: [1m0s, 7µs])
at 7: at is not a time such as 2026-12-23T19:04:05Z
at 44: took is not a length of time such as 1m30s
{"at":"2026-02-03T03:05:06Z","took":"1h0m0s","pauses":[]}`)
}
