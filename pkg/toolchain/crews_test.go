package toolchain

// crews makes values by coroutines that own memory, from threads that also use
// and free memory of their own, over and over.
const crews = `
use std.slices
type Item(name: Bytes, parts: List[List[int]], share: float, tag: u8)
fn steep(n: int) -> int:
    decreases n
    if n <= 0:
        return 1
    m = steep(n - 1)
    return (m * 3 + n) % 100003
fn wave(i: int, k: float) -> float:
    return float.sqrt(float(i) * k) - 0.5
fn mix(x: int, i: int, y: u8) -> u16:
    return (steep(i % 40) + i * 7 + y + x) % 65536
fn made(xs: List[int], names: List[Bytes], i: int) -> Item:
    mut name = "item ".clone()
    if i < len(names):
        name.append(names[i])
    mut parts: List[List[int]] = []
    for k in range(i % 5):
        mut part: List[int] = []
        for j in range(k * 9 + i % 3):
            part.push(j * i - k)
        parts.push(part)
    inner = slices.mapParallel([q for q in range(i % 11)], fn(q) = mix(i, q, 7))
    mut n = 0
    for k in range(len(inner)):
        n += inner[k]
        name.push(97 + inner[k] % 26)
    mut own: List[int] = []
    if len(xs) > 0 and -1000 < xs[i % len(xs)] < 1000:
        own.push(xs[i % len(xs)])
    own.push(n)
    parts.push(own)
    return Item(name, parts, float(n) / 7.0, n % 256)
fn several(xs: List[int], names: List[Bytes], n: int) -> List[Item]:
    mut making: List[Coroutine[Item]] = []
    for i in range(n):
        making.push(spawn made(xs, names, n - 1 - i))
    mut items: List[Item] = []
    for _ in range(len(making)):
        item = making.pop().wait()
        items.push(item)
    return items
impl crews(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut names: List[Bytes] = []
    mut kept: List[List[Item]] = []
    waves = slices.mapParallel([i for i in range(300)], fn(i) = wave(i, 1.5))
    mut sum = 0.0
    for i in range(len(waves)):
        sum = sum + waves[i]
    out.push(float.trunc(sum * 1000.0))
    for round in range(12):
        items = several(xs, names, round * len(xs))
        for i in range(len(items)):
            mut n = items[i].tag + len(items[i].parts)
            for k in range(len(items[i].name)):
                n = (n * 31 + items[i].name[k]) % 1000003
            for k in range(len(items[i].parts)):
                for j in range(len(items[i].parts[k])):
                    n = (n * 31 + items[i].parts[k][j] + 100000) % 1000003
            if items[i].share > 9.5:
                n += 1
            out.push(n)
            if len(names) < 9:
                names.push(items[i].name.clone())
        if round % 3 == 0:
            kept.push(items)
        if round % 5 == 4:
            kept.clear()
    out.push(len(kept))
    return out
`
