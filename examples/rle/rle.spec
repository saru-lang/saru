# Run-length coding of bytes.
#
# The coded form is a series of pairs COUNT, VALUE. Each pair stands for COUNT
# copies of VALUE. COUNT is from 1 to 255, so a longer run is cut into several
# pairs, each as long as it may be, and the last may be shorter. Equal bytes
# are always taken into one pair when they can be, so a coding never has two
# neighbouring pairs of one value unless the first is full (255).
#
# Decoding accepts any bytes: a pair with COUNT 0 gives nothing, and a last
# byte with no partner is ignored.

# How long the run of xs[i] that starts at i is, once k of it are counted:
# at most 255, and not past the end.
def run(xs: bytes, i: int, k: int) -> r: int:
    decreases 255 - k
    check not (0 <= i and 1 <= k <= 255 and i + k <= len(xs)) or (k <= r <= 255 and i + r <= len(xs))
    if 0 <= i and i + k < len(xs) and k < 255 and xs[i + k] == xs[i]: return run(xs, i, k + 1)
    return k

def encode_from(xs: bytes, i: int) -> bytes:
    decreases len(xs) - i
    if i < 0 or i >= len(xs): return ""
    k = run(xs, i, 1)
    return [k, xs[i]] + encode_from(xs, i + k)

def repeat(c: int, k: int) -> bytes:
    decreases k
    if k <= 0: return ""
    return repeat(c, k - 1) + [c]

spec encode(xs: bytes) -> bytes:
    return encode_from(xs, 0)

spec decode(coded: bytes) -> bytes:
    decreases len(coded)
    if len(coded) < 2: return ""
    return repeat(coded[1], coded[0]) + decode(coded[2:])

# Decoding an encoding gives back the input.
law decode_undoes_encode(xs: bytes):
    check decode(encode(xs)) == xs
