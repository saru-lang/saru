use shape

spec largest(xs: list[int]) -> m: int:
    require len(xs) > 0
    check all(x <= m for x in xs)
    check any(x == m for x in xs)

spec area(w: int, h: int) -> int:
    require 0 <= w <= 1000 and 0 <= h <= 1000
    return shape.area(shape.Box(w, h))
