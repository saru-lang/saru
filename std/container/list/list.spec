# A list that grows and shrinks at both ends, as a queue does. A List stands for
# the list of its values.

law ends_meet[T](xs: list[T], x: T):
    check ([x] + xs)[1:] == xs and (xs + [x])[:len(xs)] == xs
