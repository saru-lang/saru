# Writes identities.sa: what addition of points on a curve comes down to, as
# identities between polynomials. Singular (https://www.singular.uni-kl.de)
# finds them, so it has to be installed. Then saru fmt gives the file its layout.
#
#     python3 identities.py identities.sa
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from math import lcm

HEAD = """# What addition of points on a curve comes down to, as identities between
# polynomials. std/internal/curves/identities.py writes this file.
#
# A lemma requires that some polynomials are multiples of p, and shows that
# another one is, because it is a sum of them, each times a factor. c0, c1 and so
# on are the longer factors, and s0, s1 and so on the sum as far as it goes.
#
# The points are numbered as in (1 + 2) + 3 == 1 + (2 + 3), and s is 1 + 2, l is
# s + 3, t is 2 + 3, and r is 1 + t. Each of these four sums has a slope, as ls,
# and an inverse that belongs to it, as zs. The letters at the end of a name say
# for s, l, t and r in this order how the points lie: G for two points with a
# different x, D for a point that is taken twice, N for two points on opposite
# sides of the axis, whose sum is Nowhere, and O where one of the two is Nowhere.

use std::internal::modular

"""

HELPERS = """lemma more(s: int, c: int, a: int, p: int):
    require p > 0 and s % p == 0 and a % p == 0
    ensure (s + c * a) % p == 0
    zeroTimes(c, a, p)
    zeroSum(s, c * a, p)

lemma cancel(k: int, a: int, p: int):
    require modular.prime(p) and p > 3 and 2 <= k <= 3 and k * a % p == 0
    ensure a % p == 0
    modular.smallRest(k, p)
    modular.primeFactor(k, a, p)
"""


# Cases that no three points are in, besides those where one side is Nowhere.
NEVER = {"GDDG", "GDDD", "DGGD", "DGDD", "DDGD", "DDDG", "DDDD"}


def on_curve(i):
    x, y = "x" + i, "y" + i
    return f"{y} * {y} - {x} * {x} * {x} + 3 * {x} - b"


def add(kind, i, j, k):
    """What is known when k is the sum of the points i and j."""
    x, y, u, v, w, t = "x" + i, "y" + i, "x" + j, "y" + j, "x" + k, "y" + k
    l, z = "l" + k, "z" + k
    if kind == "O":
        return []
    if kind == "N":
        return [f"{u} - {x}", f"{y} + {v}"]
    if kind == "G":
        line = [f"{l} * ({u} - {x}) - ({v} - {y})", f"{z} * ({u} - {x}) - 1"]
    else:
        line = [f"{u} - {x}", f"{v} - {y}", f"{z} * (2 * {y}) - 1",
                f"{l} * (2 * {y}) - (3 * {x} * {x} - 3)"]
    return line + [f"{w} - ({l} * {l} - {x} - {u})", f"{t} - ({l} * ({x} - {w}) - {y})"]


def lemmas():
    """The name of each lemma, what it requires, and what it shows."""
    two = [on_curve("1"), on_curve("2")]
    for kind in "GD":
        yield "on" + kind, two + add(kind, "1", "2", "s"), [on_curve("s")]
    yield "swapG", two + add("G", "1", "2", "s") + add("G", "2", "1", "t"), ["xs - xt", "ys - yt"]
    cases = [s + l + t + r for s in "GD" for l in "GDN" for t in "GDN" for r in "GDN" if t != "N"]
    cases += [s + l + "NO" for s in "GD" for l in "GDN"]
    cases += ["NO" + t + r for t in "GD" for r in "GDN"] + ["NONO"]
    # Where l and r are both Nowhere there is nothing to show.
    for case in [c for c in cases if not (c[1] == "N" and c[3] == "N")]:
        s, l, t, r = case
        known = two + [on_curve("3")] + add(s, "1", "2", "s") + add(l, "s", "3", "l")
        known += add(t, "2", "3", "t") + add(r, "1", "t", "r")
        # A curve with a cusp or a crossing would have a point of order two that
        # is also of order four.
        if case in ("GNNO", "NOGN"):
            known.append(f"d{'t' if l == 'N' else 'r'} * (27 * b * b - 108) - 1")
        left, right = "3" if l == "O" else "l", "1" if r == "O" else "r"
        if "N" in (l, r) or case in NEVER:
            yield "combo" + case, known, ["1"]
        else:
            yield "combo" + case, known, [f"x{left} - x{right}", f"y{left} - y{right}"]


def singular(script):
    out = subprocess.run(["Singular", "-q"], input=script, capture_output=True, text=True).stdout
    if "?" in out:
        sys.exit(out)
    return out.split()


def factors(known, goal, names):
    """k and for each polynomial its factor, so that their sum is k * goal."""
    # What is computed last goes first: Singular replaces it by what it is
    # computed from, which keeps the factors short.
    order = [[a + i for i in "rlts" for a in "xy"], ["b"],
             [a + i for a in "zl" for i in "rlts"] + ["dt", "dr"]
             + ["y3", "y2", "y1", "x3", "x2", "x1"]]
    order = [block for block in ([v for v in o if v in names] for o in order) if block]
    ring = "ring r = 0, (%s), (%s); short = 0; int i; int j;" % (
        ", ".join(sum(order, [])), ", ".join(f"dp({len(o)})" for o in order))
    lift = singular(ring + f"""
        ideal known = {", ".join(known)};
        matrix m = lift(known, ideal({goal}));
        for (i = 1; i <= ncols(known); i++) {{ string(m[i, 1]); }}
        quit;""")
    k = lcm(*(int(d) for f in lift for d in re.findall(r"/(\d+)", f)))
    parts = singular(ring + "list l; string s;" + "".join(f"""
        l = factorize({k} * ({f})); s = string(l[1][1]);
        for (j = 2; j <= size(l[1]); j++) {{
            for (i = 1; i <= l[2][j]; i++) {{ s = s + "@" + string(l[1][j]); }}
        }}
        s;""" for f in lift) + "quit;")
    return k, [written(p.split("@")) for p in parts]


def written(parts):
    """A product of polynomials in the notation of Saru."""
    constant, polys = int(parts[0]), [polynomial(p) for p in parts[1:]]
    if constant < 0:
        for i, p in enumerate(polys):
            if len(p) > 1:
                polys[i] = [(-n, f) for n, f in p]
                constant = -constant
                break
    if len(polys) == 1:
        return shown([(constant * n, f) for n, f in polys[0]]), len(polys[0]) > 1
    single = [f for p in polys if len(p) == 1 for f in p[0][1]]
    text = [shown([(1, single)])] if single else []
    text += [f"({shown(p)})" for p in polys if len(p) > 1]
    if constant != 1 or not text:
        text.insert(0, str(constant))
    return " * ".join(text).replace("-1 * ", "-", 1) if constant == -1 else " * ".join(text), False


def polynomial(text):
    terms = []
    for sign, term in re.findall(r"([+-]?)([^+-]+)", text):
        n, names = -1 if sign == "-" else 1, []
        for f in term.split("*"):
            if f.isdigit():
                n *= int(f)
            else:
                name, _, power = f.partition("^")
                names += [name] * int(power or 1)
        terms.append((n, names))
    return terms


def shown(terms):
    terms = sorted(terms, key=lambda t: t[0] < 0)  # one that is added first, where there is one
    text = ""
    for n, names in terms:
        product = " * ".join(([str(abs(n))] if abs(n) != 1 or not names else []) + names)
        text += (" - " if n < 0 else " + ") + product
    return text[3:] if text.startswith(" + ") else "-" + text[3:]


def lemma(args):
    name, known, goals = args
    names = set(re.findall(r"[a-z]\w*", " ".join(known + goals)))
    w = [f"lemma {name}(p: int, b: int, "
         + ", ".join(f"{n}: int" for n in sorted(names - {"b"})) + "):"]
    w.append("    require modular.prime(p) and p > 3")
    w += [f"    require ({h}) % p == 0" for h in known]
    w += ["    ensure false" if g == "1" else f"    ensure ({g}) % p == 0" for g in goals]
    known, step = list(known), 0
    for goal in goals:
        k, parts = factors(known, goal, names)
        total = "0"
        for h, (f, isSum) in zip(known, parts):
            if f == "0":
                continue
            if len(f) > 30:
                w.append(f"    c{step} = {f}")
                f, isSum = f"c{step}", False
            w.append(f"    more({total}, {f}, {h}, p)")
            product = f"({f}) * ({h})" if isSum else f"{f} * ({h})"
            w.append(f"    s{step} = " + (f"{total} + {product}" if total != "0" else product))
            total = f"s{step}"
            step += 1
        whole = "1" if goal == "1" else f"({goal})"
        w.append(f"    assert {k} * {whole} == {total}" if k > 1 else f"    assert {goal} == {total}")
        for q in (2, 3):
            while k % q == 0:
                k //= q
                rest = f"{k} * {whole}" if k > 1 else goal
                w.append(f"    cancel({q}, {rest}, p)")
        if k > 1:
            sys.exit(f"{name} needs {k} to have an inverse")
        known.append(goal)
    if goals == ["1"]:
        w.append("    modular.smallRest(1, p)")
    return "\n".join(w) + "\n"


with ThreadPoolExecutor(4) as pool:
    text = HEAD + "\n".join(pool.map(lemma, lemmas())) + "\n" + HELPERS
open(sys.argv[1], "w").write(text)
