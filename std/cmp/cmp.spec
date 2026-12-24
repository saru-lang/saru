# Which of two values comes first.

# A type whose values stand in one order. No two of them share a place, so two
# values of which neither comes before the other are the same.
interface Ordered:
    spec before(self, b: Self) -> bool
    law one_way(self, b: Self):
        check not (self.before(b) and b.before(self))
    law leads_on(self, b: Self, c: Self):
        check not (self.before(b) and b.before(c)) or self.before(c)
    law decides(self, b: Self):
        check self.before(b) or b.before(self) or self == b

def int.before(self, b: int) -> bool: return self < b
def bool.before(self, b: bool) -> bool: return not self and b

# Text comes in the order of its bytes, and before any longer text that starts
# with it.
def bytes.before(self, b: bytes) -> bool:
    decreases len(self)
    if len(b) == 0: return False
    if len(self) == 0: return True
    return self[0] < b[0] or self[0] == b[0] and self[1:].before(b[1:])

spec min[T: Ordered](a: T, b: T) -> T:
    return b if b.before(a) else a

spec max[T: Ordered](a: T, b: T) -> T:
    return b if a.before(b) else a
