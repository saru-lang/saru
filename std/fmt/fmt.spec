# Texts put together from others. strconv makes texts of numbers.

# s with fill ahead of it, until it has width bytes.
spec pad_left(s: bytes, width: int, fill: int) -> bytes:
    require width <= 0x1000000000000 and 0 <= fill < 256
    return [fill for i in range(width - len(s))] + s

spec pad_right(s: bytes, width: int, fill: int) -> bytes:
    require width <= 0x1000000000000 and 0 <= fill < 256
    return s + [fill for i in range(width - len(s))]

# How many places form has for texts, from i on.
def places(form: bytes, i: int) -> n: int:
    decreases len(form) - i
    check n >= 0
    if i < 0 or i + 1 >= len(form): return 0
    if form[i] != '%': return places(form, i + 1)
    return places(form, i + 2) + (1 if form[i + 1] == 's' else 0)

def filled(form: bytes, parts: list[bytes], i: int, k: int) -> bytes:
    decreases len(form) - i
    if i < 0 or i >= len(form): return ""
    if form[i] != '%' or i + 1 >= len(form): return [form[i]] + filled(form, parts, i + 1, k)
    if form[i + 1] == 's' and 0 <= k < len(parts): return parts[k] + filled(form, parts, i + 2, k + 1)
    if form[i + 1] == '%': return "%" + filled(form, parts, i + 2, k)
    return [form[i]] + filled(form, parts, i + 1, k)

# form with the parts in place of each "%s", and "%" for "%%".
spec sprintf(form: bytes, parts: list[bytes]) -> bytes:
    require places(form, 0) == len(parts)
    return filled(form, parts, 0, 0)
