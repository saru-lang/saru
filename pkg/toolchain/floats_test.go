package toolchain

// floats uses every operation on floats, more of them at once than there are
// registers, in memory, across calls and in recursion.
const floats = `
type Pair(x: float, tag: u8, y: float)
type Shape = Dot | Line(length: float) | Box(w: float, h: float)
fn less(a: float, b: float) -> bool:
    return a < b
fn area(s: Shape) -> float:
    match s:
        case Dot:
            return 0.0
        case Line(l):
            return -l
        case Box(w, h):
            return w * h
fn deep(n: int, x: float) -> float:
    decreases n
    if n <= 0:
        return x
    y = deep(n - 1, x * 0.75 + 1.0)
    return y / 3.0 + x
fn many(s: float, t: float) -> float:
    aa = s * 1.0 + t / 2.5
    bb = s * 2.0 + t / 3.5
    cc = s * 3.0 + t / 4.5
    dd = s * 4.0 + t / 5.5
    ee = s * 5.0 + t / 6.5
    ff = s * 6.0 + t / 7.5
    gg = s * 7.0 + t / 8.5
    hh = s * 8.0 + t / 9.5
    ii = s * 9.0 + t / 10.5
    jj = s * 10.0 + t / 11.5
    kk = s * 11.0 + t / 12.5
    ll = s * 12.0 + t / 13.5
    mm = s * 13.0 + t / 14.5
    nn = s * 14.0 + t / 15.5
    oo = s * 15.0 + t / 16.5
    pp = s * 16.0 + t / 17.5
    qq = s * 17.0 + t / 18.5
    rr = s * 18.0 + t / 19.5
    ss = s * 19.0 + t / 20.5
    tt = s * 20.0 + t / 21.5
    mut n = 0.0
    for i in range(6):
        n = n * 0.5 + aa * bb + bb * cc + cc * dd + dd * ee + ee * ff + ff * gg + gg * hh + hh * ii + ii * jj + jj * kk + kk * ll + ll * mm + mm * nn + nn * oo + oo * pp + pp * qq + qq * rr + rr * ss + ss * tt - deep(i, n)
    return n + aa - bb - cc - dd - ee - ff - gg - hh - ii - jj - kk - ll - mm - nn - oo - pp - qq - rr - ss - tt

fn across(xs: List[float], k: float) -> List[float]:
    mut a = xs.own()
    mut b: List[float] = []
    mut rows: List[List[float]] = []
    for i in range(len(xs)):
        b.push(xs[i] / 3.0 + k)
    for i in range(len(a)):
        a[i] = a[i] * k + float.sqrt(float.abs(b[i])) - float.floor(xs[i] * b[0])
    for i in range(1, len(a)):
        a[i] = float.fma(xs[i - 1], -k, b[i]) / (a[i] + 2.0) + float.ceil(b[i])
    for i in range(len(a)):
        mut x = k - b[i]
        if a[i] < b[i] and not (b[i] <= k):
            x = a[i]
        b[i] = x
    rows.push(a)
    rows.push(b)
    for r in range(2):
        for i in range(1, len(rows[r])):
            rows[r][i] = rows[1][i - 1] + rows[0][i]
    for i in range(1, len(xs)):
        rows[0][i] = rows[0][i - 1] * 0.5 + rows[0][i]
    last = rows[1].clone()
    mut out = rows[0].clone()
    out.append(last)
    return out
fn passes(xs: view List[float], wide: int) -> List[float]:
    mut line: List[float] = []
    mut most: List[float] = []
    for j in range(wide):
        line.push(0.0)
        most.push(1.0)
    high = len(xs) // wide
    for k in range(high):
        f = xs[k] - 0.5
        for j in range(wide):
            line[j] = line[j] / 1.5 + f * xs[k * wide + j]
    for k in range(1, high):
        for j in range(wide):
            mut x = most[j]
            if x < xs[k * wide + j] - xs[j]:
                x = xs[k * wide + j] - xs[j]
            most[j] = x
    line.append(most)
    return line
impl floats(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut pairs: List[Pair] = []
    mut every: List[float] = []
    mut sum = 0.0
    mut low = 1.5e300
    mut nans = 0
    for i in range(len(xs)):
        mut x = float(xs[i])
        if xs[i] > 5000 or xs[i] < -5000:
            x = float.ofBits(xs[i])
        y = ifSmall(x)
        every.push(x)
        pairs.push(Pair(x, 7, y))
        sum += x * 0.1
        if x < low:
            low = x
        if float.isNan(x) or x <= 3.0:
            nans += 1
        mut shape = Dot
        if x > 0.0:
            shape = Box(x, 2.5)
        if x > 100.0:
            shape = Line(y)
        out.push(float.bits(area(shape)))
        out.push(float.bits(float.sqrt(x)))
        out.push(float.bits(float.floor(y)))
        out.push(float.bits(float.ceil(y)))
        out.push(float.bits(float.abs(-x)))
        out.push(float.bits(float.fma(x, y, sum)))
        out.push(float.trunc(x))
        out.push(float.trunc(-y))
        if less(y, x):
            out.push(1)
        if not (y <= x) and not float.isNan(y - x):
            out.push(2)
        if x == y or x != low:
            out.push(3)
    other = every.clone()
    for i in range(len(pairs)):
        p = pairs[i].clone()
        pairs[i].y = p.x - p.y
        every[i] = pairs[i].y
        out.push(float.bits(many(p.x, pairs[i].y)))
    mut long = every.clone()
    long.append(every)
    long.append(every)
    mut wide = across(long, 1.25)
    for n in range(1, 12):
        wide.append(passes(long, n))
    for i in range(len(wide)):
        out.push(float.bits(wide[i]))
    if every == other:
        out.push(4)
    out.push(nans)
    out.push(float.bits(sum))
    out.push(float.bits(low))
    out.push(float.bits(-0.0))
    out.push(float.bits(-31.0 + 0.1328125 - 1.0e-9))
    return out
fn ifSmall(x: float) -> float:
    mut y = x / 7.0
    if y < 1.0:
        y = x + 0.3
    return y
`
