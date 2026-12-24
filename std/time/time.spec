# The clock, dates, and lengths of time.

use std.strconv

# A program asks for these through os.Time.
type Ask = Now
    | Sleep(ms: int)

const END = 9007199254740992    # every time, in milliseconds since 1970, is less than this

# Dates

const DAY = 86400000            # milliseconds

type Date(year: int, month: int, day: int)

def is_leap(year: int) -> bool:
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)

def month_length(year: int, month: int) -> int:
    if month == 2: return 29 if is_leap(year) else 28
    return 30 if month in [4, 6, 9, 11] else 31

def is_date(d: Date) -> bool:
    return 1 <= d.year <= 9999 and 1 <= d.month <= 12 and 1 <= d.day <= month_length(d.year, d.month)

# The days of the months ahead of this one.
def days_before(year: int, month: int) -> int:
    decreases month
    if month <= 1: return 0
    return days_before(year, month - 1) + month_length(year, month - 1)

# The day of the year, which begins with 1.
def year_day(d: Date) -> int:
    return days_before(d.year, d.month) + d.day

# Days since 1970-01-01, which is day 0.
spec day_number(d: Date) -> n: int:
    require is_date(d)
    y = d.year - 1
    return 365 * y + y // 4 - y // 100 + y // 400 + year_day(d) - 719163

const FIRST_DAY = -719162       # 0001-01-01
const LAST_DAY = 2932896        # 9999-12-31

law day_number_fits(d: Date) for day_number:
    require is_date(d)
    check FIRST_DAY <= day_number(d) <= LAST_DAY

spec date_of(n: int) -> d: Date:
    require FIRST_DAY <= n <= LAST_DAY
    check is_date(d) and day_number(d) == n

# No two dates have the same number, so date_of has only one answer.
law one_date(a: Date, b: Date):
    require is_date(a) and is_date(b) and day_number(a) == day_number(b)
    check a == b

# 0 is Sunday. 1970-01-01 was a Thursday.
spec weekday(n: int) -> int:
    require FIRST_DAY <= n <= LAST_DAY
    return (n + 4) % 7

# A moment as clocks and calendars show it at a place that is offset minutes
# ahead of UTC.

type Moment(date: Date, hour: int, minute: int, second: int, ms: int, offset: int)

def is_moment(m: Moment) -> bool:
    return is_date(m.date) and 0 <= m.hour < 24 and 0 <= m.minute < 60 and 0 <= m.second < 60 and 0 <= m.ms < 1000 and -1440 < m.offset < 1440

# Milliseconds since 1970-01-01 00:00 UTC.
spec unix(m: Moment) -> t: int:
    require is_moment(m)
    return day_number(m.date) * DAY + ((m.hour * 60 + m.minute - m.offset) * 60 + m.second) * 1000 + m.ms

spec moment(t: int, offset: int) -> m: Moment:
    require -1440 < offset < 1440 and (FIRST_DAY + 1) * DAY <= t < LAST_DAY * DAY
    check is_moment(m) and m.offset == offset and unix(m) == t

# Moments as text

# n with zeros ahead of it, until it has width digits.
def padded(n: int, width: int) -> bytes:
    decreases width
    if width <= 0: return ""
    return padded(n // 10, width - 1) + ['0' + n % 10]

def offset_text(offset: int) -> bytes:
    if offset == 0: return "Z"
    size = -offset if offset < 0 else offset
    return ("-" if offset < 0 else "+") + padded(size // 60, 2) + ":" + padded(size % 60, 2)

# As in 2026-12-23T19:04:05.250Z or 2026-12-23T19:04:05+08:00.
spec format_rfc3339(m: Moment) -> bytes:
    require is_moment(m)
    return padded(m.date.year, 4) + "-" + padded(m.date.month, 2) + "-" + padded(m.date.day, 2) + "T" + padded(m.hour, 2) + ":" + padded(m.minute, 2) + ":" + padded(m.second, 2) + ("" if m.ms == 0 else "." + padded(m.ms, 3)) + offset_text(m.offset)

type Parsed = Read(m: Moment) | Bad

def is_digits(s: bytes) -> bool:
    return all('0' <= c <= '9' for c in s)

def digits_end(s: bytes, i: int) -> r: int:
    decreases len(s) - i
    check r >= i and (r == i or r <= len(s))
    if i < 0 or i >= len(s) or not '0' <= s[i] <= '9': return i
    return digits_end(s, i + 1)

# The minutes that text such as "Z" or "-03:30" stands for, or 1440.
def offset_of(zone: bytes) -> int:
    if zone == "Z": return 0
    if len(zone) != 6 or not zone[0] in "+-" or zone[3] != ':' or not is_digits(zone[1:3] + zone[4:]): return 1440
    hours = strconv.number(zone[1:3])
    minutes = strconv.number(zone[4:])
    if hours >= 24 or minutes >= 60: return 1440
    return (hours * 60 + minutes) * (-1 if zone[0] == '-' else 1)

# A second may have any number of digits after the point. Those after the third
# are left out.
spec parse_rfc3339(s: bytes) -> Parsed:
    if len(s) < 20 or not is_digits(s[:4] + s[5:7] + s[8:10] + s[11:13] + s[14:16] + s[17:19]): return Bad
    if [s[4], s[7], s[10], s[13], s[16]] != "--T::": return Bad
    end = digits_end(s, 20) if s[19] == '.' else 19
    if end == 20: return Bad
    ms = strconv.number((s[20:end] + "000")[:3])
    date = Date(strconv.number(s[:4]), strconv.number(s[5:7]), strconv.number(s[8:10]))
    m = Moment(date, strconv.number(s[11:13]), strconv.number(s[14:16]), strconv.number(s[17:19]), ms, offset_of(s[end:]))
    return Read(m) if is_moment(m) else Bad

law parse_reads_format(m: Moment):
    require is_moment(m)
    check parse_rfc3339(format_rfc3339(m)) == Read(m)

def name_of(names: bytes, k: int) -> bytes:
    return names[3 * k:3 * k + 3]

# As HTTP and mail write it: Wed, 23 Dec 2026 19:04:05 GMT.
spec format_http(m: Moment) -> bytes:
    require is_moment(m) and m.offset == 0
    return name_of("SunMonTueWedThuFriSat", (day_number(m.date) + 4) % 7) + ", " + padded(m.date.day, 2) + " " + name_of("JanFebMarAprMayJunJulAugSepOctNovDec", m.date.month - 1) + " " + padded(m.date.year, 4) + " " + padded(m.hour, 2) + ":" + padded(m.minute, 2) + ":" + padded(m.second, 2) + " GMT"
