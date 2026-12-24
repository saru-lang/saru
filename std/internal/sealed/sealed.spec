# Messages that nobody without the key can read, or change without being
# noticed: ChaCha20 with Poly1305, after RFC 8439.

use std.encoding.binary
use std.internal.chacha20
use std.internal.poly1305

# Zeros that make a length a multiple of 16.
def filling(n: int) -> bytes: return [0 for i in range((16 - n % 16) % 16)]

def key_of_tag(key: bytes, nonce: bytes) -> bytes:
    return chacha20.block(key, 0, nonce)[:32]

# What the tag is made for: open is sent as it is, and hidden is encrypted.
def covered(open: bytes, hidden: bytes) -> bytes:
    return open + filling(len(open)) + hidden + filling(len(hidden))
        + binary.as_little(len(open), 8) + binary.as_little(len(hidden), 8)

def tag_of(key: bytes, nonce: bytes, open: bytes, hidden: bytes) -> bytes:
    return poly1305.tag(key_of_tag(key, nonce), covered(open, hidden))

def crossed(key: bytes, nonce: bytes, data: bytes) -> bytes:
    return [data[i] ^ chacha20.block(key, 1 + i // 64, nonce)[i % 64] for i in range(len(data))]

# One key must never take the same nonce for two messages.
spec seal(key: bytes, nonce: bytes, open: bytes, data: bytes) -> bytes:
    require len(key) == 32 and len(nonce) == 12 and len(data) < 0x100000000 and len(open) < 0x100000000
    hidden = crossed(key, nonce, data)
    return hidden + tag_of(key, nonce, open, hidden)

type Opened = Good(data: bytes) | Forged

spec unseal(key: bytes, nonce: bytes, open: bytes, s: bytes) -> Opened:
    require len(key) == 32 and len(nonce) == 12 and len(s) < 0x100000000 and len(open) < 0x100000000
    if len(s) < 16: return Forged
    hidden = s[:len(s) - 16]
    if tag_of(key, nonce, open, hidden) != s[len(hidden):]: return Forged
    return Good(crossed(key, nonce, hidden))
