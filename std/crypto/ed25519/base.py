# Writes base.sa of std/crypto/ed25519: the 32 rows of 8 multiples of the
# Ed25519 base point that baseTimes reads, and the proofs that they hold what
# they should.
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

def phex(v):
    return "0x%x" % v

def point(r, j):
    x, y = E[(r, j)]
    return "Point(%s, %s, 1, %s)" % (phex(x), phex(y), phex(x * y % P))

out = sys.argv[1]
w = []
w.append("# The base point's multiples for signed radix-16 counting: row r holds")
w.append("# j * 256**r * B for j = 1..8. std/crypto/ed25519/base.py writes this file.")
w.append("use std.internal.field25519")
w.append("use std.math.bits")
w.append("")

def write_entry(r, j):
    x, y = E[(r, j)]
    t = x * y % P
    w.append("fn entry_%d_%d() -> Spot:" % (r, j))
    if r == 0 and j % 2 == 1:
        w.append("    ensure onC(asPoint(result)) and sameP(asPoint(result), few(%d * bits.two(8 * %d), base())) and result.z.n == 1" % (j, r))
    else:
        w.append("    ensure onC(asPoint(result)) and sameP(asPoint(result), few(%d * bits.two(8 * %d), base()))" % (j, r))
    w.append("    x: field25519.Element = %s" % limbs(x))
    w.append("    y: field25519.Element = %s" % limbs(y))
    w.append("    z: field25519.Element = field25519.small(1)")
    w.append("    t: field25519.Element = %s" % limbs(t))
    w.append("    s = Spot(x, y, z, t)")
    w.append("    proof:")
    if r == 0 and j % 2 == 1:
        w.append("        assert z.n == 1")
    w.append("        assert asPoint(s) == %s" % point(r, j))
    w.append("        entryLiteral_%d_%d()" % (r, j))
    w.append("        equalBase(asPoint(s), %s, %d * bits.two(8 * %d))" % (point(r, j), j, r))
    w.append("    return s")
    w.append("")

for r in range(32):
    for j in range(1, 9):
        write_entry(r, j)
for j in (9, 11, 13, 15):
    write_entry(0, j)

# proofs about the literal points
for r in range(32):
    T = "bits.two(8 * %d)" % r
    for j in range(1, 9):
        x, y = E[(r, j)]
        t = x * y % P
        pt = point(r, j)
        w.append("proof entryLiteral_%d_%d():" % (r, j))
        w.append("    ensure onC(%s)" % pt)
        w.append("    ensure sameP(%s, few(%d * %s, base()))" % (pt, j, T))
        if r == 0 and j == 1:
            w.append("    baseOnC()")
            w.append("    fewOne(base())")
            w.append("    assert 1 * %s == 1" % T)
            w.append("    assert %s == base()" % pt)
            w.append("    assert sameP(%s, few(1, base()))" % pt)
            w.append("    assert onC(%s)" % pt)
        elif j == 1:
            w.append("    assert sameP(%s, sixteen(sixteen(%s)))" % (pt, point(r - 1, 1)))
            w.append("    entryLiteral_%d_1()" % (r - 1))
            w.append("    baseOnC()")
            w.append("    rowStepPoint(%s, bits.two(8 * %d))" % (point(r - 1, 1), r - 1))
            w.append("    bits.twoAdds(8 * %d, 8)" % (r - 1))
            w.append("    assert bits.two(8) == 256")
            w.append("    assert %s == 256 * bits.two(8 * %d)" % (T, r - 1))
            w.append("    sixteenOnC(%s)" % point(r - 1, 1))
            w.append("    sixteenOnC(sixteen(%s))" % point(r - 1, 1))
            w.append("    onCFacts(sixteen(sixteen(%s)))" % point(r - 1, 1))
            w.append("    sameTrans(%s, sixteen(sixteen(%s)), few(256 * bits.two(8 * %d), base()))" % (pt, point(r - 1, 1), r - 1))
            w.append("    assert sameP(%s, few(%s, base()))" % (pt, T))
            w.append("    baseOnC()")
            w.append("    fewOnC(%s, base())" % T)
            w.append("    assert 0 <= %s.x and %s.x < field25519.prime" % (pt, pt))
            w.append("    assert 0 <= %s.y and %s.y < field25519.prime" % (pt, pt))
            w.append("    assert 0 <= %s.z and %s.z < field25519.prime" % (pt, pt))
            w.append("    assert 0 <= %s.t and %s.t < field25519.prime" % (pt, pt))
            w.append("    assert %s.t == %s.x * %s.y %% field25519.prime" % (pt, pt, pt))
            w.append("    onCFromSameAffine(%s, few(%s, base()))" % (pt, T))
            w.append("    assert onC(%s)" % pt)
        else:
            w.append("    assert sameP(%s, sumOf(%s, %s))" % (pt, point(r, j - 1), point(r, 1)))
            w.append("    entryLiteral_%d_%d()" % (r, j - 1))
            w.append("    entryLiteral_%d_1()" % r)
            w.append("    baseOnC()")
            w.append("    rowAddPoint(%s, %s, %d * %s, %s)" % (point(r, j - 1), point(r, 1), j - 1, T, T))
            w.append("    assert %d * %s + %s == %d * %s" % (j - 1, T, T, j, T))
            w.append("    sumOfCurve(%s, %s)" % (point(r, j - 1), point(r, 1)))
            w.append("    onCFacts(sumOf(%s, %s))" % (point(r, j - 1), point(r, 1)))
            w.append("    sameTrans(%s, sumOf(%s, %s), few(%d * %s, base()))" % (pt, point(r, j - 1), point(r, 1), j, T))
            w.append("    assert sameP(%s, few(%d * %s, base()))" % (pt, j, T))
            w.append("    baseOnC()")
            w.append("    fewOnC(%d * %s, base())" % (j, T))
            w.append("    assert 0 <= %s.x and %s.x < field25519.prime" % (pt, pt))
            w.append("    assert 0 <= %s.y and %s.y < field25519.prime" % (pt, pt))
            w.append("    assert 0 <= %s.z and %s.z < field25519.prime" % (pt, pt))
            w.append("    assert 0 <= %s.t and %s.t < field25519.prime" % (pt, pt))
            w.append("    assert %s.t == %s.x * %s.y %% field25519.prime" % (pt, pt, pt))
            w.append("    onCFromSameAffine(%s, few(%d * %s, base()))" % (pt, j, T))
            w.append("    assert onC(%s)" % pt)
        w.append("")


# proofs of the odd multiples of the base point
for j in (9, 11, 13, 15):
    k = j - 8
    x, y = E[(0, j)]
    t = x * y % P
    pt = point(0, j)
    T = "bits.two(8 * 0)"
    w.append("proof entryLiteral_0_%d():" % j)
    w.append("    ensure onC(%s)" % pt)
    w.append("    ensure sameP(%s, few(%d * %s, base()))" % (pt, j, T))
    w.append("    assert sameP(%s, sumOf(%s, %s))" % (pt, point(0, 8), point(0, k)))
    w.append("    entryLiteral_0_8()")
    w.append("    entryLiteral_0_%d()" % k)
    w.append("    baseOnC()")
    w.append("    rowAddPoint(%s, %s, 8 * %s, %d * %s)" % (point(0, 8), point(0, k), T, k, T))
    w.append("    assert 8 * %s + %d * %s == %d * %s" % (T, k, T, j, T))
    w.append("    sumOfCurve(%s, %s)" % (point(0, 8), point(0, k)))
    w.append("    onCFacts(sumOf(%s, %s))" % (point(0, 8), point(0, k)))
    w.append("    sameTrans(%s, sumOf(%s, %s), few(%d * %s, base()))" % (pt, point(0, 8), point(0, k), j, T))
    w.append("    assert sameP(%s, few(%d * %s, base()))" % (pt, j, T))
    w.append("    baseOnC()")
    w.append("    fewOnC(%d * %s, base())" % (j, T))
    w.append("    assert 0 <= %s.x and %s.x < field25519.prime" % (pt, pt))
    w.append("    assert 0 <= %s.y and %s.y < field25519.prime" % (pt, pt))
    w.append("    assert 0 <= %s.z and %s.z < field25519.prime" % (pt, pt))
    w.append("    assert 0 <= %s.t and %s.t < field25519.prime" % (pt, pt))
    w.append("    assert %s.t == %s.x * %s.y %% field25519.prime" % (pt, pt, pt))
    w.append("    onCFromSameAffine(%s, few(%d * %s, base()))" % (pt, j, T))
    w.append("    assert onC(%s)" % pt)
    w.append("")


# one row function per row, then rowAt chooses the row
for r in range(32):
    w.append("fn row%d() -> Row:" % r)
    for j in range(1, 9):
        field = "abcdefgh"[j - 1]
        w.append("    ensure onC(asPoint(result.%s)) and sameP(asPoint(result.%s), few(%d * bits.two(8 * %d), base()))" % (field, field, j, r))
    for j in range(1, 9):
        w.append("    e%d = entry_%d_%d()" % (j, r, j))
    w.append("    row = Row(%s)" % ", ".join("e%d" % j for j in range(1, 9)))
    w.append("    proof:")
    for j in range(1, 9):
        field = "abcdefgh"[j - 1]
        w.append("        assert row.%s == e%d" % (field, j))
    w.append("    return row")
    w.append("")


w.append("fn rowAt(r: int) -> Row:")
w.append("    require 0 <= r and r < 32")
for j in range(1, 9):
    field = "abcdefgh"[j - 1]
    w.append("    ensure onC(asPoint(result.%s)) and sameP(asPoint(result.%s), few(%d * bits.two(8 * r), base()))" % (field, field, j))

def emit_dispatch(lo, hi, indent):
    ind = " " * indent
    if hi - lo == 1:
        k = lo
        w.append(ind + "row = row%d()" % k)
        w.append(ind + "proof:")
        pi = ind + "    "
        w.append(pi + "assert r == %d" % k)
        w.append(pi + "assert bits.two(8 * r) == bits.two(8 * %d)" % k)
        for j in range(1, 9):
            field = "abcdefgh"[j - 1]
            w.append(pi + "assert onC(asPoint(row.%s)) and sameP(asPoint(row.%s), few(%d * bits.two(8 * r), base()))" % (field, field, j))
        w.append(ind + "return row")
        return
    mid = (lo + hi) // 2
    w.append(ind + "if r < %d:" % mid)
    emit_dispatch(lo, mid, indent + 4)
    w.append(ind + "else:")
    emit_dispatch(mid, hi, indent + 4)

emit_dispatch(0, 32, 4)
open(out, "w").write("\n".join(w) + "\n")
