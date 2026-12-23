spec find(target: int, xs: list[int]) -> at: int:
    require all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1))
    check -1 <= at < len(xs)
    check at == -1 or xs[at] == target
    check at != -1 or all(x != target for x in xs)
