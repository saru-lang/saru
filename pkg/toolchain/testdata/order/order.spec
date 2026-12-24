use std.cmp
use std.slices

type Version(major: int, minor: int)

def Version.before(self, b: Version) -> bool:
    return self.major < b.major or self.major == b.major and self.minor < b.minor

spec sorted(xs: list[int]) -> list[int]:
    return slices.sort(xs)

# Those above zero go last, and otherwise all stay as they are.
def key(x: int) -> Version: return Version(1 if x > 0 else 0, 0)

spec by_sign(xs: list[int]) -> list[int]:
    return slices.order([key(x) for x in xs])

spec newest(xs: list[int]) -> int:
    require len(xs) > 0
    return slices.max([Version(7, x) for x in xs]).minor

law newest_is_last(a: Version, b: Version):
    require a.before(b)
    check cmp.max(a, b) == b and cmp.min(b, a) == a

law texts_too():
    check slices.sort(["b", "ab", "a"]) == ["a", "ab", "b"]
