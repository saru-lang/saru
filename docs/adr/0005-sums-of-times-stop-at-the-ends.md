# Sums of times stop at the ends

`time.now() + 5 * time.second` stands in functions without a `require`, so a sum of times must be right for every operand. A result that would not fit is the last value there is, and the promise of the operator says so.

A `require` that the sum fits would have to be passed on by everyone who keeps a time in a field, although no such sum ever fails. A failure while the program runs is what the proof is there to exclude. Bounds that are narrow enough for a sum of two do not hold for a sum of three. What stopping at the end costs is a condition in the laws: `(t + d) - t == d` holds only where `t + d` is on the calendar. As a limit, the end means what a reader expects, for the longest wait has no end.

A `Duration` is one number of 64 bits with nanoseconds, 292 years at most. With two numbers it would reach as far as the calendar, and each division, such as `d // time.millisecond`, would need 128 bits. A `Time` has two, seconds and nanoseconds, because one would end in the year 2262, and dates reach to 9999.

Go keeps the clock that measures within its `Time`, where nobody sees whether a value has it. Here `time.monotonic()` gives a `Duration`, the time since some moment before the program began. A third type would refuse to mix it up with other lengths, but the mistake that happens is to compare it with the time of day, and that the two types refuse.
