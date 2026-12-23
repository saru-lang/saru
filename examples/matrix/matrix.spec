# Multiplies two square matrices of N rows. The input holds one byte for each
# element, row by row, and the second matrix follows the first. The answer
# adds up the elements of the product, each cut down to a small whole number.

const N = 1024
const SCALE = 0.0625

def cell(data: bytes, at: int) -> float:
    return float(data[at]) * SCALE

# Floats are added in the order of k, which decides how each step is rounded.
def element(data: bytes, i: int, j: int) -> float:
    return sum(cell(data, i * N + k) * cell(data, N * N + k * N + j) for k in range(N))

def small(x: float) -> n: int:
    check 0 <= n < 65536
    n = float.trunc(x)
    return n % 65536 if n > 0 else 0

def row(data: bytes, i: int) -> int:
    return sum(small(element(data, i, j)) for j in range(N))

spec product(data: bytes) -> int:
    require len(data) == 2 * N * N
    return sum(row(data, i) for i in range(N))
