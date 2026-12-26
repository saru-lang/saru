# Writes base.sa of std/crypto/ed25519: the 32 rows of 8 multiples of the
# Ed25519 base point that baseTimes reads, and the proofs that they hold what
# they should. Then saru fmt gives the file its layout.
#
#     python3 base.py base.sa
import sys

P = 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed
D = 0x52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3
BX = 0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a
BY = 0x6666666666666666666666666666666666666666666666666666666666666658
BT = 0x67875f0fd78b766566ea4e8e64abe37d20f09f80775152f56dde8ab3a5b7dda3
assert BX * BY % P == BT
assert (BY * BY - BX * BX - 1 - D * BX * BX * BY * BY) % P == 0

def add(A, B):
    x1, y1 = A
    x2, y2 = B
    t = D * x1 * y1 % P * (x2 * y2) % P
    x3 = (x1 * y2 + y1 * x2) % P * pow((1 + t) % P, -1, P) % P
    y3 = (y1 * y2 + x1 * x2) % P * pow((1 - t) % P, -1, P) % P
    return (x3, y3)

B = (BX, BY)
rowbase = [B]
for r in range(1, 32):
    q = rowbase[-1]
    for _ in range(8):
        q = add(q, q)
    rowbase.append(q)
E = {}
for r in range(32):
    E[(r, 1)] = rowbase[r]
    for j in range(2, 9):
        E[(r, j)] = add(E[(r, j - 1)], rowbase[r])
for (r, j), (x, y) in E.items():
    assert (y * y - x * x - 1 - D * x * x * y * y) % P == 0, (r, j)

# The odd multiples of the base point for the width-5 NAF.
for j in (9, 11, 13, 15):
    E[(0, j)] = add(E[(0, 8)], E[(0, j - 8)])
    x, y = E[(0, j)]
    assert (y * y - x * x - 1 - D * x * x * y * y) % P == 0, (0, j)

def limbs(v):
    return "field25519.limbs(%s)" % ", ".join(hex((v >> (51 * k)) & (2**51 - 1)) for k in range(5))

HEAD = """# The base point's multiples for signed radix-16 counting: row r holds
# j * 256**r * B for j = 1..8. std/crypto/ed25519/base.py writes this file.
#
# at_3_4 is the entry 4 of row 3 as a point, and entry_3_4 the same as the code
# holds it. entryIs_3_4 shows what it is by an addition of two entries before it.

use std::internal::field25519
use std::math::bits
"""

HELPERS = """# p is the base point n times, in the only way to write it that has z == 1.
fn isEntry(p: Point, n: int) -> bool:
    return onC(p) and sameP(p, few(n, base()))

fn isShort(p: Point) -> bool:
    m = field25519.prime
    return 0 <= p.x < m and 0 <= p.y < m and p.z == 1 and p.t == p.x * p.y % m

# Field a holds the base point 1 * 256**r times, and field h 8 * 256**r times.
fn isRow(row: Row, r: int) -> bool:
    return (
        onC(asPoint(row.a)) and sameP(asPoint(row.a), few(1 * bits.two(8 * r), base())) and
        onC(asPoint(row.b)) and sameP(asPoint(row.b), few(2 * bits.two(8 * r), base())) and
        onC(asPoint(row.c)) and sameP(asPoint(row.c), few(3 * bits.two(8 * r), base())) and
        onC(asPoint(row.d)) and sameP(asPoint(row.d), few(4 * bits.two(8 * r), base())) and
        onC(asPoint(row.e)) and sameP(asPoint(row.e), few(5 * bits.two(8 * r), base())) and
        onC(asPoint(row.f)) and sameP(asPoint(row.f), few(6 * bits.two(8 * r), base())) and
        onC(asPoint(row.g)) and sameP(asPoint(row.g), few(7 * bits.two(8 * r), base())) and
        onC(asPoint(row.h)) and sameP(asPoint(row.h), few(8 * bits.two(8 * r), base()))
    )

lemma nextEntry(p: Point, a: Point, b: Point, m: int, n: int):
    require m >= 0 and n >= 0 and isEntry(a, m) and isEntry(b, n)
    require isShort(p) and sameP(p, sumOf(a, b))
    ensure isEntry(p, m + n)
    baseOnC()
    rowAddPoint(a, b, m, n)
    sumOfCurve(a, b)
    isEntryBySame(p, sumOf(a, b), m + n)

# Row r + 1 begins with 256 times the first entry of row r.
lemma nextRow(p: Point, a: Point, r: int):
    require r >= 0 and isEntry(a, 1 * bits.two(8 * r))
    require isShort(p) and sameP(p, sixteen(sixteen(a)))
    ensure isEntry(p, 1 * bits.two(8 * (r + 1)))
    baseOnC()
    rowStepPoint(a, bits.two(8 * r))
    bits.twoAdds(8 * r, 8)
    assert bits.two(8) == 256
    assert bits.two(8 * (r + 1)) == 256 * bits.two(8 * r)
    sixteenOnC(a)
    sixteenOnC(sixteen(a))
    isEntryBySame(p, sixteen(sixteen(a)), 256 * bits.two(8 * r))

lemma isEntryBySame(p: Point, q: Point, n: int):
    require n >= 0 and isShort(p) and onC(q) and sameP(p, q) and sameP(q, few(n, base()))
    ensure isEntry(p, n)
    baseOnC()
    onCFacts(q)
    sameTrans(p, q, few(n, base()))
    fewOnC(n, base())
    onCFromSameAffine(p, few(n, base()))
"""

out = sys.argv[1]
w = [HEAD]

def count(r, j):
    return "%d * bits.two(8 * %d)" % (j, r)

def write_entry(r, j):
    x, y = E[(r, j)]
    t = x * y % P
    name = "%d_%d" % (r, j)
    unit = " and result.z.n == 1" if r == 0 and j % 2 == 1 else ""
    w.append("fn entry_%s() -> Spot:" % name)
    w.append("    ensure onC(asPoint(result)) and sameP(asPoint(result), few(%s, base()))%s" % (count(r, j), unit))
    w.append("    x: field25519.Element = %s" % limbs(x))
    w.append("    y: field25519.Element = %s" % limbs(y))
    w.append("    z: field25519.Element = field25519.small(1)")
    w.append("    t: field25519.Element = %s" % limbs(t))
    w.append("    s = Spot(x, y, z, t)")
    w.append("    proof:")
    w.append("        assert asPoint(s) == at_%s()" % name)
    w.append("        entryIs_%s()" % name)
    w.append("    return s")
    w.append("")
    w.append("fn at_%s() -> Point:" % name)
    w.append("    return Point(0x%x, 0x%x, 1, 0x%x)" % (x, y, t))
    w.append("")
    w.append("lemma entryIs_%s():" % name)
    w.append("    ensure isEntry(at_%s(), %s)" % (name, count(r, j)))
    if (r, j) == (0, 1):
        w.append("    baseOnC()")
        w.append("    fewOne(base())")
        w.append("    assert at_0_1() == base()")
    elif j == 1:
        w.append("    entryIs_%d_1()" % (r - 1))
        w.append("    nextRow(at_%d_1(), at_%d_1(), %d)" % (r, r - 1, r - 1))
    else:
        k = 8 if j > 8 else j - 1
        w.append("    entryIs_%d_%d()" % (r, k))
        if j - k != k:
            w.append("    entryIs_%d_%d()" % (r, j - k))
        w.append("    nextEntry(at_%s(), at_%d_%d(), at_%d_%d(), %s, %s)"
                 % (name, r, k, r, j - k, count(r, k), count(r, j - k)))
    w.append("")

for r in range(32):
    for j in range(1, 9):
        write_entry(r, j)
for j in (9, 11, 13, 15):
    write_entry(0, j)
w.append(HELPERS)

# one row function per row, then rowAt chooses the row
for r in range(32):
    w.append("fn row%d() -> Row:" % r)
    w.append("    ensure isRow(result, %d)" % r)
    for j in range(1, 9):
        w.append("    e%d = entry_%d_%d()" % (j, r, j))
    w.append("    return Row(%s)" % ", ".join("e%d" % j for j in range(1, 9)))
    w.append("")

w.append("fn rowAt(r: int) -> Row:")
w.append("    require 0 <= r < 32")
w.append("    ensure isRow(result, r)")

def emit_dispatch(lo, hi, indent):
    ind = " " * indent
    if hi - lo == 1:
        w.append(ind + "return row%d()" % lo)
        return
    mid = (lo + hi) // 2
    w.append(ind + "if r < %d:" % mid)
    emit_dispatch(lo, mid, indent + 4)
    if hi - lo == 2:
        w.append(ind + "return row%d()" % mid)
        return
    emit_dispatch(mid, hi, indent)

emit_dispatch(0, 32, 4)
open(out, "w").write("\n".join(w) + "\n")
