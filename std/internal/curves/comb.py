# Writes base.sa of the module of a curve: the comb table of its base point that
# curves.baseTimes reads, and the proof that it holds what it should.
#
#     python3 comb.py p256 ../p256/base.sa
import sys

CURVES = {
    "p256": dict(
        p=0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff,
        x=0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
        y=0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5,
        limbs=4, words="four"),
    "p384": dict(
        p=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff,
        x=0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,
        y=0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f,
        limbs=6, words="six"),
}
name, out = sys.argv[1], sys.argv[2]
cv = CURVES[name]
p, n = cv["p"], cv["limbs"]
s = 16 * n  # the teeth are 2 ** (s * t) apart, and 4 * s bits are as many as a number has
val = "val%d" % n
names = "abcdef"[:n]

def add(P, Q):
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        l = (3 * x1 * x1 - 3) * pow(2 * y1, -1, p) % p
    else:
        l = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)

def tooth(j):
    return sum(2 ** (s * t) for t in range(4) if j >> t & 1)

G = (cv["x"], cv["y"])
teeth = [G]
for t in range(1, 4):
    P = teeth[-1]
    for _ in range(s):
        P = add(P, P)
    teeth.append(P)
E = [G]  # entry 0 holds the base point as well
for j in range(1, 16):
    low = j & -j
    E.append(teeth[low.bit_length() - 1] if j == low else add(E[j - low], E[low]))

R = 1 << (64 * n)
def limbs(v):
    m = v * R % p
    return [(m >> (64 * k)) & (2**64 - 1) for k in range(n)]

L = []
for (x, y) in E:
    L += limbs(x) + limbs(y)
stride = 2 * n
curve = "curves.%s()" % name

w = []
w.append("use std.internal.curves")
w.append("use std.internal.modular")
w.append("")
w.append("# Entry j of the table is tooth(j, %d) times the base point, and entry 0 the" % s)
w.append("# base point. std/internal/curves/comb.py writes this file.")
w.append("")

def number(j, o):
    return "%s(%s)" % (val, ", ".join("0x%x" % L[stride * j + o + k] for k in range(n)))

for j in range(16):
    x, y = E[j]
    w.append("proof baseAt%d():" % j)
    w.append("    ensure curves.isBase[Element](curves.Spot(Element(0x%x), Element(0x%x)), %s, curves.tooth(%d, %d))" % (x, y, curve, j, s))
    w.append("    c = %s" % curve)
    w.append("    g = curves.At(c.x, c.y)")
    w.append("    curves.%sGrouped()" % name)
    w.append("    curves.%sBase()" % name)
    w.append("    assert curves.tooth(%d, %d) == 0x%x" % (j, s, tooth(j)))
    if j == 1:
        w.append("    assert curves.times(c, 1, g) == g")
    elif j > 1 and j & (j - 1) == 0:
        t = j.bit_length() - 1
        prev = teeth[t - 1]
        w.append("    baseAt%d()" % (j >> 1))
        w.append("    curves.timesTimes(c, 0x%x, 0x%x, g)" % (2 ** s, 2 ** (s * (t - 1))))
        P = prev
        for _ in range(s):
            w.append("    modular.onlyInverse(2 * 0x%x, 0x%x, c.p)" % (P[1], pow(2 * P[1], -1, p)))
            P = add(P, P)
        w.append("    assert curves.times(c, 0x%x, curves.At(0x%x, 0x%x)) == curves.At(0x%x, 0x%x)" % (2 ** s, prev[0], prev[1], x, y))
    elif j > 1:
        low = j & -j
        q, b = E[j - low], E[low]
        w.append("    baseAt%d()" % (j - low))
        w.append("    baseAt%d()" % low)
        w.append("    curves.timesAdds(c, 0x%x, 0x%x, g)" % (tooth(j - low), tooth(low)))
        if q[0] == b[0]:
            w.append("    modular.onlyInverse(2 * 0x%x, 0x%x, c.p)" % (q[1], pow(2 * q[1], -1, p)))
        else:
            w.append("    modular.onlyInverse(0x%x - 0x%x, 0x%x, c.p)" % (b[0], q[0], pow(b[0] - q[0], -1, p)))
        w.append("    assert curves.sumOf(c, curves.At(0x%x, 0x%x), curves.At(0x%x, 0x%x)) == curves.At(0x%x, 0x%x)" % (q[0], q[1], b[0], b[1], x, y))
    w.append("")

def element(j, o):
    return "Element.fromLimbs(%s)" % ", ".join("0x%x" % L[stride * j + o + k] for k in range(n))
for j in range(16):
    x, y = E[j]
    X, Y = number(j, 0), number(j, n)
    w.append("fn entry%d() -> curves.Spot[Element]:" % j)
    w.append("    ensure curves.isBase[Element](result, %s, curves.tooth(%d, %d))" % (curve, j, s))
    w.append("    proof:")
    w.append("        baseAt%d()" % j)
    w.append("        assert %s < prime and %s * backP %% prime == 0x%x" % (X, X, x))
    w.append("        assert %s < prime and %s * backP %% prime == 0x%x" % (Y, Y, y))
    w.append("    return curves.Spot(%s, %s)" % (element(j, 0), element(j, n)))
    w.append("")
w.append("impl baseEntries() -> List[curves.Spot[Element]]:")
for j in range(16):
    w.append("    e%d = entry%d()" % (j, j))
w.append("    t = [%s]" % ", ".join("e%d" % j for j in range(16)))
for j in range(16):
    w.append("    assert t[%d] == e%d and curves.isBase[Element](t[%d], %s, curves.tooth(%d, %d))" % (j, j, j, curve, j, s))
w.append("    return t")
open(out, "w").write("\n".join(w) + "\n")
