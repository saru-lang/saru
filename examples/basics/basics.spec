def count(xs: list[int], v: int, n: int) -> int:
    decreases n
    if n <= 0: return 0
    return count(xs, v, n - 1) + (1 if xs[n - 1] == v else 0)

spec maximum(xs: list[int]) -> m: int:
    require len(xs) > 0
    check all(xs[i] <= m for i in range(len(xs)))
    check any(xs[i] == m for i in range(len(xs)))

spec count_ones(xs: list[int]) -> int:
    return count(xs, 1, len(xs))

spec sort(before: list[int]) -> after: list[int]:
    check len(after) == len(before)
    check all(after[i] <= after[i + 1] for i in range(len(after) - 1))
    check all(count(after, v, len(after)) == count(before, v, len(before)) for v in before)
