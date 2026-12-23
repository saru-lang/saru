package toolchain

// crews makes values in parallel that own memory, from threads that also use
// and free memory of their own, over and over.
const crews = `
struct Item { name: bytes, parts: [[i64]], share: float, tag: u8 }
fn steep(n: i64) -> i64 decreases n {
    if n <= 0 { return 1 }
    let m = steep(n - 1)
    return (m * 3 + n) % 100003
}
fn wave(i: i64, k: float) -> float { return float.sqrt(float(i) * k) - 0.5 }
fn mix(x: i64, i: i64, y: u8) -> u16 { return (steep(i % 40) + i * 7 + y + x) % 65536 }
fn made(xs: [i64], names: [bytes], i: i64) -> Item {
    let mut name = "item ".own()
    if i < len(names) {
        name.append(names[i])
    }
    let mut parts: [[i64]] = []
    for k in range(i % 5) {
        let mut part: [i64] = []
        for j in range(k * 9 + i % 3) {
            part.push(j * i - k)
        }
        parts.push(part)
    }
    let inner = [parallel mix(i, q, 7) for q in range(i % 11)]
    let mut n = 0
    for k in range(len(inner)) {
        n += inner[k]
        name.push(97 + inner[k] % 26)
    }
    let mut own: [i64] = []
    if len(xs) > 0 and -1000 < xs[i % len(xs)] < 1000 {
        own.push(xs[i % len(xs)])
    }
    own.push(n)
    parts.push(own)
    return Item(name, parts, float(n) / 7.0, n % 256)
}
fn crews(xs: [i64]) -> [i64] implements crews {
    let mut out: [i64] = []
    let mut names: [bytes] = []
    let mut kept: [[Item]] = []
    let waves = [parallel wave(i, 1.5) for i in range(300)]
    let mut sum = 0.0
    for i in range(len(waves)) {
        sum = sum + waves[i]
    }
    out.push(float.trunc(sum * 1000.0))
    for round in range(12) {
        let items = [parallel made(xs, names, i) for i in range(round * len(xs))]
        for i in range(len(items)) {
            let mut n = items[i].tag + len(items[i].parts)
            for k in range(len(items[i].name)) {
                n = (n * 31 + items[i].name[k]) % 1000003
            }
            for k in range(len(items[i].parts)) {
                for j in range(len(items[i].parts[k])) {
                    n = (n * 31 + items[i].parts[k][j] + 100000) % 1000003
                }
            }
            if items[i].share > 9.5 { n += 1 }
            out.push(n)
            if len(names) < 9 {
                names.push(items[i].name.clone())
            }
        }
        if round % 3 == 0 {
            kept.push(items)
        }
        if round % 5 == 4 {
            kept.clear()
        }
    }
    out.push(len(kept))
    return out
}
`
