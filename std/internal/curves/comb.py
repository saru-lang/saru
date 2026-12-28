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
m = 4
s = 16 * n  # the teeth are 2 ** (s * t) apart, and 4 * s bits are as many as a number has
q = s // m  # how many columns each comb has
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
# S[k] is 2 ** (k * q) times the base point.
S = [G]
for _ in range(1, 4 * m):
    P = S[-1]
    for _ in range(q):
        P = add(P, P)
    S.append(P)
E = [None] * (16 * m)
for i in range(m):
    E[16 * i] = G  # entry 0 of each comb is never counted
    for j in range(1, 16):
        if j & (j - 1) == 0:
            E[16 * i + j] = S[i + 4 * (j.bit_length() - 1)]
        else:
            low = j & -j
            E[16 * i + j] = add(E[16 * i + j - low], E[16 * i + low])

R = 1 << (64 * n)
def limbs(v):
    mnt = v * R % p
    return [(mnt >> (64 * k)) & (2**64 - 1) for k in range(n)]

L = []
for (x, y) in E:
    L += limbs(x) + limbs(y)
stride = 2 * n
curve = "curves.%s()" % name

w = []
w.append("# Entry 16 * i + j is tooth(j, %d) * 2 ** (i * %d) times the base point," % (s, q))
w.append("# and entry 16 * i the base point. std/internal/curves/comb.py writes this file.")
w.append("")
w.append("use std::internal::curves")
w.append("use std::internal::modular")
w.append("use std::math::bits")
w.append("")

def number(j, o):
    return "%s(%s)" % (val, ", ".join("0x%x" % L[stride * j + o + k] for k in range(n)))

def mult(i, j):
    return tooth(j) * (1 << (i * q))

for idx in range(16 * m):
    i, j = idx // 16, idx % 16
    x, y = E[idx]
    w.append("proof baseAt%d():" % idx)
    w.append("    ensure curves.isBase[Element](curves.Spot(Element(0x%x), Element(0x%x)), %s, curves.tooth(%d, %d) * bits.two(%d * %d))" % (x, y, curve, j, s, i, q))
    w.append("    c = %s" % curve)
    w.append("    g = curves.At(c.x, c.y)")
    w.append("    curves.%sGrouped()" % name)
    w.append("    curves.%sBase()" % name)
    if j == 0:
        w.append("    assert curves.tooth(0, %d) == 0" % s)
        w.append("    assert curves.tooth(0, %d) * bits.two(%d * %d) == 0" % (s, i, q))
    elif j & (j - 1) == 0:
        t = j.bit_length() - 1
        k = i + 4 * t
        w.append("    assert curves.tooth(%d, %d) == 0x%x" % (j, s, tooth(j)))
        w.append("    assert bits.two(%d * %d) == 0x%x" % (i, q, 1 << (i * q)))
        w.append("    assert curves.tooth(%d, %d) * bits.two(%d * %d) == 0x%x" % (j, s, i, q, 1 << (k * q)))
        if k == 0:
            w.append("    assert curves.times(c, 1, g) == g")
        else:
            prev_k = k - 1
            prev_i, prev_t = prev_k % 4, prev_k // 4
            prev_j = 1 << prev_t
            prev_idx = 16 * prev_i + prev_j
            prev = S[prev_k]
            w.append("    baseAt%d()" % prev_idx)
            w.append("    assert curves.tooth(%d, %d) * bits.two(%d * %d) == 0x%x" % (prev_j, s, prev_i, q, 1 << (prev_k * q)))
            w.append("    assert 0x%x * 0x%x == 0x%x" % (1 << q, 1 << (prev_k * q), 1 << (k * q)))
            w.append("    curves.timesTimes(c, 0x%x, 0x%x, g)" % (1 << q, 1 << (prev_k * q)))
            P = prev
            for _ in range(q):
                w.append("    modular.onlyInverse(2 * 0x%x, 0x%x, c.p)" % (P[1], pow(2 * P[1], -1, p)))
                P = add(P, P)
            assert P == (x, y)
            w.append("    assert curves.times(c, 0x%x, curves.At(0x%x, 0x%x)) == curves.At(0x%x, 0x%x)" % (1 << q, prev[0], prev[1], x, y))
    else:
        low = j & -j
        rest = j - low
        idx_rest, idx_low = 16 * i + rest, 16 * i + low
        shift = 1 << (i * q)
        m_rest, m_low, m_tot = tooth(rest) * shift, tooth(low) * shift, tooth(j) * shift
        w.append("    assert curves.tooth(%d, %d) == 0x%x" % (j, s, tooth(j)))
        w.append("    assert bits.two(%d * %d) == 0x%x" % (i, q, shift))
        w.append("    assert curves.tooth(%d, %d) * bits.two(%d * %d) == 0x%x" % (j, s, i, q, m_tot))
        w.append("    assert curves.tooth(%d, %d) * bits.two(%d * %d) == 0x%x" % (rest, s, i, q, m_rest))
        w.append("    assert curves.tooth(%d, %d) * bits.two(%d * %d) == 0x%x" % (low, s, i, q, m_low))
        w.append("    baseAt%d()" % idx_rest)
        w.append("    baseAt%d()" % idx_low)
        w.append("    curves.timesAdds(c, 0x%x, 0x%x, g)" % (m_rest, m_low))
        w.append("    assert 0x%x + 0x%x == 0x%x" % (m_rest, m_low, m_tot))
        qpt, bpt = E[idx_rest], E[idx_low]
        if qpt[0] == bpt[0]:
            w.append("    modular.onlyInverse(2 * 0x%x, 0x%x, c.p)" % (qpt[1], pow(2 * qpt[1], -1, p)))
        else:
            w.append("    modular.onlyInverse(0x%x - 0x%x, 0x%x, c.p)" % (bpt[0], qpt[0], pow(bpt[0] - qpt[0], -1, p)))
        w.append("    assert curves.sumOf(c, curves.At(0x%x, 0x%x), curves.At(0x%x, 0x%x)) == curves.At(0x%x, 0x%x)" % (qpt[0], qpt[1], bpt[0], bpt[1], x, y))
    w.append("")

def element(j, o):
    return "Element.fromLimbs(%s)" % ", ".join("0x%x" % L[stride * j + o + k] for k in range(n))

for idx in range(16 * m):
    i, j = idx // 16, idx % 16
    x, y = E[idx]
    X, Y = number(idx, 0), number(idx, n)
    w.append("fn entry%d() -> curves.Spot[Element]:" % idx)
    w.append("    ensure result == curves.Spot(Element(0x%x), Element(0x%x))" % (x, y))
    w.append("    proof:")
    w.append("        baseAt%d()" % idx)
    w.append("        assert %s < prime and %s * backP %% prime == 0x%x" % (X, X, x))
    w.append("        assert %s < prime and %s * backP %% prime == 0x%x" % (Y, Y, y))
    w.append("    return curves.Spot(%s, %s)" % (element(idx, 0), element(idx, n)))
    w.append("")

w.append("fn entryAt(idx: int) -> curves.Spot[Element]:")
w.append("    require 0 <= idx and idx < %d" % (16 * m))
w.append("    ensure curves.isBase[Element](result, %s, curves.tooth(idx %% 16, %d) * bits.two((idx // 16) * %d))" % (curve, s, q))

def emit_dispatch(lo, hi, indent):
    ind = " " * indent
    if hi - lo == 1:
        k = lo
        x, y = E[k]
        i, j = k // 16, k % 16
        mul = mult(i, j)
        w.append(ind + "proof:")
        w.append(ind + "    assert idx == %d" % k)
        w.append(ind + "    assert idx == 16 * %d + %d" % (i, j))
        w.append(ind + "    bits.divided(idx, 16, %d, %d)" % (i, j))
        w.append(ind + "    assert idx %% 16 == %d and idx // 16 == %d" % (j, i))
        w.append(ind + "    assert curves.tooth(%d, %d) == 0x%x" % (j, s, tooth(j)))
        w.append(ind + "    assert bits.two(%d * %d) == 0x%x" % (i, q, 1 << (i * q)))
        w.append(ind + "    assert curves.tooth(idx %% 16, %d) * bits.two((idx // 16) * %d) == 0x%x" % (s, q, mul))
        w.append(ind + "e = entry%d()" % k)
        w.append(ind + "proof:")
        w.append(ind + "    baseAt%d()" % k)
        w.append(ind + "    assert e == curves.Spot(Element(0x%x), Element(0x%x))" % (x, y))
        w.append(ind + "    assert curves.isBase[Element](e, %s, curves.tooth(idx %% 16, %d) * bits.two((idx // 16) * %d))" % (curve, s, q))
        w.append(ind + "return e")
        return
    mid = (lo + hi) // 2
    w.append(ind + "if idx < %d:" % mid)
    emit_dispatch(lo, mid, indent + 4)
    w.append(ind + "else:")
    emit_dispatch(mid, hi, indent + 4)

emit_dispatch(0, 16 * m, 4)
w.append("")

w.append("impl baseEntries() -> List[curves.Spot[Element]]:")
w.append("    mut t: List[curves.Spot[Element]] = []")
w.append("    proof:")
w.append("        assert len(t) == 0")
w.append("        assert all(curves.isBase[Element](t[k], %s, curves.tooth(k %% 16, %d) * bits.two((k // 16) * %d)) for k in range(0))" % (curve, s, q))
w.append("    mut idx = 0")
w.append("    while idx < %d:" % (16 * m))
w.append("        invariant 0 <= idx and idx <= %d" % (16 * m))
w.append("        invariant len(t) == idx")
w.append("        invariant all(curves.isBase[Element](t[k], %s, curves.tooth(k %% 16, %d) * bits.two((k // 16) * %d)) for k in range(idx))" % (curve, s, q))
w.append("        decreases %d - idx" % (16 * m))
w.append("        e = entryAt(idx)")
w.append("        t.push(e)")
w.append("        proof:")
w.append("            assert len(t) == idx + 1")
w.append("            assert all(curves.isBase[Element](t[k], %s, curves.tooth(k %% 16, %d) * bits.two((k // 16) * %d)) for k in range(idx + 1)):" % (curve, s, q))
w.append("                if k < idx:")
w.append("                    pass")
w.append("                else:")
w.append("                    assert k == idx")
w.append("                    assert curves.isBase[Element](t[idx], %s, curves.tooth(idx %% 16, %d) * bits.two((idx // 16) * %d))" % (curve, s, q))
w.append("        idx = idx + 1")
w.append("    out = t")
w.append("    proof:")
w.append("        assert out == t")
w.append("        assert len(out) == %d" % (16 * m))
w.append("        shown: List[curves.Spot[Element]] = out")
w.append("        assert len(shown) == %d" % (16 * m))
w.append("        bits.divided(%d, %d, %d, 0)" % (s, m, q))
w.append("        assert %d // %d == %d" % (s, m, q))
w.append("        assert all(all(curves.isBase[Element](shown[16 * i + j], %s, curves.tooth(j, %d) * bits.two(i * (%d // %d))) for j in range(16)) for i in range(%d)):" % (curve, s, s, m, m))
w.append("            assert all(curves.isBase[Element](shown[16 * i + j], %s, curves.tooth(j, %d) * bits.two(i * (%d // %d))) for j in range(16)):" % (curve, s, s, m))
w.append("                bits.divided(16 * i + j, 16, i, j)")
w.append("                assert 0 <= 16 * i + j and 16 * i + j < %d" % (16 * m))
w.append("                assert curves.isBase[Element](shown[16 * i + j], %s, curves.tooth((16 * i + j) %% 16, %d) * bits.two(((16 * i + j) // 16) * %d))" % (curve, s, q))
w.append("                assert curves.tooth((16 * i + j) %% 16, %d) * bits.two(((16 * i + j) // 16) * %d) == curves.tooth(j, %d) * bits.two(i * (%d // %d))" % (s, q, s, s, m))
w.append("    return out")
open(out, "w").write("\n".join(w) + "\n")
