# A queue that always gives the smallest value next.

use std.cmp
use std.slices

# A Heap stands for the list of its values in order. This is how it changes
# when x is put in; taking the smallest leaves h[1:].
def with_value[T: cmp.Ordered](h: list[T], x: T) -> list[T]:
    return slices.sort(h + [x])

law with_value_has_it[T: cmp.Ordered](h: list[T], x: T, y: T):
    check (y in with_value(h, x)) == (y in h or y == x)
    check len(with_value(h, x)) == len(h) + 1 and slices.is_sorted(with_value(h, x))
