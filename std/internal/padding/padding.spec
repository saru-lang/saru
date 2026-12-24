# How a hash fills a message up to whole blocks, after FIPS 180-4: a bit, zeros,
# and the length in bits in the last eighth of a block.

use std.encoding.binary

def padded(data: bytes, block: int) -> bytes:
    size = block // 8
    return data + [0x80] + [0 for i in range((2 * block - 1 - size - len(data) % block) % block)]
        + binary.as_big(8 * len(data), size)

# What is hashed after the whole blocks of data itself.
spec rest(data: bytes, block: int) -> bytes:
    require 8 <= block <= 128
    return padded(data, block)[len(data) // block * block:]
