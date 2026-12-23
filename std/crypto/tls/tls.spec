# The side of a client in TLS 1.3, after RFC 8446. It touches no network: it
# says what to send, and is told what came.
#
#   start      gives the first bytes to send
#   receive    is given whatever came, and gives data once the connection is open
#   send       gives the bytes that carry data
#
# It offers one set of methods: X25519 to agree on a key, ChaCha20 with Poly1305
# to encrypt and SHA-256. The server must show a certificate for the host. No
# time that anything here takes is proved not to tell a secret.

use std.crypto.ecdh
use std.crypto.ecdsa
use std.crypto.hkdf
use std.crypto.hmac
use std.crypto.rsa
use std.crypto.sha256
use std.crypto.sha512
use std.crypto.x509
use std.internal.sealed

# One direction: the secret that its keys come from, and how many records have
# used them.
type Side(secret: bytes, key: bytes, nonce: bytes, count: int)

# What is waited for. Data flows only when it is open.
type Stage = Hello | Extensions | Certificates | Proof | Finish | Open
    | Closed                    # the server has said that no more comes
    | Broken(why: Why)
type Why = Refused              # the server gave up
    | Wrong                     # a message that is not as it must be
    | Forged                    # somebody changed or made up what came
    | Untrusted(verdict: x509.Verdict)
    | Worn                      # the keys have served too often

# seen is all messages of the greeting so far, and secret what the next keys
# come from. input is the start of a record of which the rest has not come, and
# message the start of a message.
type Tls(stage: Stage, host: bytes, seen: bytes, secret: bytes, key: x509.Key, ours: Side, theirs: Side,
    input: bytes, message: bytes)

# The state after something came, what to send now, and the data that came.
type Result(state: Tls, reply: bytes, data: bytes)

const LIMIT = 0x1000000000000   # records for one key
const LONGEST = 0x20000         # bytes of a message
const PIECE = 16384             # bytes of data in a record

const GREETING = 22             # kinds of records
const ALERT = 21
const DATA = 23

# n in two bytes, or in three.
def two(n: int) -> bytes: return [n // 256 % 256, n % 256]
def three(n: int) -> bytes: return [n // 65536 % 256, n // 256 % 256, n % 256]

def number(s: bytes, at: int, count: int) -> int:
    decreases count
    if count <= 0: return 0
    return 256 * number(s, at, count - 1) + s[at + count - 1]

def zeros(n: int) -> bytes: return [0 for i in range(n)]

# Keys

def label(name: bytes, context: bytes, length: int) -> bytes:
    return two(length) + [6 + len(name)] + "tls13 " + name + [len(context)] + context

def derived(secret: bytes, name: bytes, context: bytes, length: int) -> bytes:
    return hkdf.expand(secret, label(name, context, length), length) if 0 <= length <= 8160 else ""

def side(secret: bytes) -> Side:
    return Side(secret, derived(secret, "key", "", 32), derived(secret, "iv", "", 12), 0)

# The secret that comes after another one, when something new is mixed in.
def next_secret(secret: bytes, mixed_in: bytes) -> bytes:
    return hkdf.extract(derived(secret, "derived", sha256.sha256(""), 32), mixed_in)

def first_secret() -> bytes: return hkdf.extract("", zeros(32))

# Shows that who has the secret has seen the same messages.
def finish(secret: bytes, seen: bytes) -> bytes:
    return hmac.hmac(derived(secret, "finished", "", 32), sha256.sha256(seen))

# Records

# The nonce of a record is that of its side, changed by the number of the record.
def nonce(s: Side) -> bytes:
    return s.nonce[:4] + [s.nonce[4 + i] ^ (s.count >> 8 * (7 - i)) % 256 for i in range(8)]

def is_side(s: Side) -> bool:
    return len(s.secret) == 32 and len(s.key) == 32 and len(s.nonce) == 12 and 0 <= s.count <= LIMIT
        and all(0 <= b < 256 for b in s.nonce)

def head(length: int) -> bytes: return [DATA, 3, 3] + two(length)

# A record that hides its kind and at most PIECE bytes.
def wrapped(s: Side, kind: int, data: bytes) -> bytes:
    begin = head(len(data) + 17)
    return begin + sealed.seal(s.key, nonce(s), begin, data + [kind])

type Inner = Is(kind: int, data: bytes) | None

# The kind stands after the data, and zeros may follow it.
def inner(s: bytes, n: int) -> Inner:
    decreases n
    if n <= 0 or n > len(s): return None
    return inner(s, n - 1) if s[n - 1] == 0 else Is(s[n - 1], s[:n - 1])

def unwrapped(s: Side, whole: bytes) -> Inner:
    match sealed.unseal(s.key, nonce(s), whole[:5], whole[5:]):
        case Good(data): return inner(data, len(data))
        case Forged: return None

def used(s: Side) -> Side: return s.with(count = s.count + 1)

law comes_back(s: Side, kind: int, data: bytes):
    require is_side(s) and s.count < LIMIT and 0 < kind < 256 and len(data) <= PIECE and all(0 <= b < 256 for b in data)
    check unwrapped(s, wrapped(s, kind, data)) == Is(kind, data)

# The first message

def extension(kind: int, value: bytes) -> bytes: return two(kind) + two(len(value)) + value

def offers(host: bytes, public: bytes) -> bytes:
    return extension(0, two(len(host) + 3) + [0] + two(len(host)) + host)       # the name of the host
        + extension(10, [0, 2, 0, 0x1d])                                        # X25519
        + extension(13, "\x00\x0e\x04\x03\x05\x03\x08\x04\x04\x01\x05\x01\x06\x01\x06\x03")     # kinds of signatures
        + extension(43, [2, 3, 4])                                              # TLS 1.3
        + extension(51, [0, 36, 0, 0x1d, 0, 32] + public)

def hello(host: bytes, chance: bytes, public: bytes) -> bytes:
    offered = offers(host, public)
    body = [3, 3] + chance + [0, 0, 2, 0x13, 3, 1, 0] + two(len(offered)) + offered
    return [1] + three(len(body)) + body

def is_sound(t: Tls) -> bool:
    return 0 < len(t.host) <= 253 and len(t.secret) == 32 and is_side(t.ours) and is_side(t.theirs)
        and len(t.input) < 65540 and len(t.message) < LONGEST

# chance and secret are 32 bytes each that nobody can foresee and that never
# serve again. The host is a name in small letters.
spec start(host: bytes, chance: bytes, secret: bytes) -> r: Result:
    require 0 < len(host) <= 253 and len(chance) == 32 and len(secret) == 32
    message = hello(host, chance, ecdh.public_key(secret))
    none = Side(zeros(32), zeros(32), zeros(12), 0)
    return Result(Tls(Hello, host, message, secret, x509.Other, none, none, "", ""), [GREETING, 3, 1] + two(len(message)) + message, "")

# The answers. Each message has its kind, its length in three bytes and as many bytes.

def broken(r: Result, why: Why) -> Result: return r.with(state = r.state.with(stage = Broken(why)))

# The value of an extension among those from at on, or "" if there is none.
def value_of(s: bytes, kind: int, at: int) -> bytes:
    decreases len(s) - at
    if at < 0 or at + 4 > len(s): return ""
    end = at + 4 + number(s, at + 2, 2)
    if end < at + 4 or end > len(s): return ""
    return s[at + 4:end] if number(s, at, 2) == kind else value_of(s, kind, end)

# Whether the server chose what was offered. Its message is as long as it says.
def is_answer(m: bytes) -> bool:
    return len(m) >= 44 and m[0] == 2 and m[4:6] == [3, 3] and m[38:42] == [0, 0x13, 3, 0] and number(m, 42, 2) == len(m) - 44
        and value_of(m[44:], 43, 0) == [3, 4]
        and len(value_of(m[44:], 51, 0)) == 36 and value_of(m[44:], 51, 0)[:4] == [0, 0x1d, 0, 32]

# From here on all is encrypted.
def answered(r: Result, m: bytes) -> Result:
    t = r.state
    if not is_answer(m): return broken(r, Wrong)
    shared = ecdh.shared(t.secret, value_of(m[44:], 51, 0)[4:])
    if shared == zeros(32): return broken(r, Wrong)
    secret = next_secret(first_secret(), shared)
    seen = t.seen + m
    return r.with(state = t.with(stage = Extensions, seen = seen, secret = secret,
        ours = side(derived(secret, "c hs traffic", sha256.sha256(seen), 32)),
        theirs = side(derived(secret, "s hs traffic", sha256.sha256(seen), 32))))

# The certificates from at on, each with its length and extensions, which are
# not looked at. A list that is not as it must be ends early.
def certificates(m: bytes, at: int) -> list[bytes]:
    decreases len(m) - at
    if at < 0 or at + 3 > len(m): return []
    end = at + 3 + number(m, at, 3)
    if end < at + 3 or end + 2 > len(m): return []
    after = end + 2 + number(m, end, 2)
    if after < end + 2 or after > len(m): return []
    return [m[at + 3:end]] + certificates(m, after)

def judged(r: Result, m: bytes, trusted: list[x509.Cert], now: int) -> Result:
    if len(m) < 8 or m[0] != 11 or m[4] != 0 or number(m, 5, 3) != len(m) - 8: return broken(r, Wrong)
    verdict = x509.judge(r.state.host, certificates(m, 8), trusted, now)
    match verdict:
        case Trusted(key): return r.with(state = r.state.with(stage = Proof, seen = r.state.seen + m, key = key))
        case _: return broken(r, Untrusted(verdict))

# What the server signs, to show that the certificate is its own.
def claim(seen: bytes) -> bytes:
    return [' ' for i in range(64)] + "TLS 1.3, server CertificateVerify" + [0] + sha256.sha256(seen)

def is_signed(key: x509.Key, seen: bytes, kind: int, signature: bytes) -> bool:
    match key:
        case Rsa(k): return kind == 0x0804 and rsa.verify_pss(k, sha256.sha256(claim(seen)), signature)
        case Ec(curve, point):
            match curve:
                case P256: return kind == 0x0403 and x509.is_ec_signed(curve, point, sha256.sha256(claim(seen)), signature)
                case P384: return kind == 0x0503 and x509.is_ec_signed(curve, point, sha512.sha384(claim(seen)), signature)
        case Other: return False

def proved(r: Result, m: bytes) -> Result:
    t = r.state
    if len(m) < 8 or m[0] != 15 or number(m, 6, 2) != len(m) - 8: return broken(r, Wrong)
    if not is_signed(t.key, t.seen, number(m, 4, 2), m[8:]): return broken(r, Forged)
    return r.with(state = t.with(stage = Finish, seen = t.seen + m))

# The server has shown that it saw the same messages, and so does the client.
def finished(r: Result, m: bytes) -> Result:
    t = r.state
    if m[0] != 20 or m[4:] != finish(t.theirs.secret, t.seen): return broken(r, Forged)
    if t.ours.count >= LIMIT: return broken(r, Worn)
    seen = t.seen + m
    secret = next_secret(t.secret, zeros(32))
    return Result(t.with(stage = Open, seen = "", secret = zeros(32),
            ours = side(derived(secret, "c ap traffic", sha256.sha256(seen), 32)),
            theirs = side(derived(secret, "s ap traffic", sha256.sha256(seen), 32))),
        r.reply + wrapped(t.ours, GREETING, [20, 0, 0, 32] + finish(t.ours.secret, seen)), r.data)

def renewed(s: Side) -> Side: return side(derived(s.secret, "traffic upd", "", 32))

# A server that takes new keys may ask for the same.
def updated(r: Result, m: bytes) -> Result:
    t = r.state
    if len(m) != 5 or m[4] > 1: return broken(r, Wrong)
    if m[4] == 0: return r.with(state = t.with(theirs = renewed(t.theirs)))
    if t.ours.count >= LIMIT: return broken(r, Worn)
    return r.with(state = t.with(theirs = renewed(t.theirs), ours = renewed(t.ours)),
        reply = r.reply + wrapped(t.ours, GREETING, [24, 0, 0, 1, 0]))

# is_last says that nothing follows the message in its record. That must be so
# where new keys begin.
def answer(r: Result, m: bytes, is_last: bool, trusted: list[x509.Cert], now: int) -> Result:
    match r.state.stage:
        case Hello: return answered(r, m) if is_last else broken(r, Wrong)
        case Extensions:
            if m[0] != 8: return broken(r, Wrong)
            return r.with(state = r.state.with(stage = Certificates, seen = r.state.seen + m))
        case Certificates: return judged(r, m, trusted, now)
        case Proof: return proved(r, m)
        case Finish: return finished(r, m) if is_last else broken(r, Wrong)
        case Open:
            if m[0] == 4: return r                      # a ticket for a later visit, which is not used
            return updated(r, m) if m[0] == 24 and is_last else broken(r, Wrong)
        case _: return r

def is_over(s: Stage) -> bool: return s is Closed or s is Broken

# The messages that s has from at on. The start of one is kept.
def answers(r: Result, s: bytes, at: int, trusted: list[x509.Cert], now: int) -> Result:
    decreases len(s) - at
    if is_over(r.state.stage) or at < 0: return r
    if at + 4 > len(s): return r.with(state = r.state.with(message = s[at:]))
    end = at + 4 + number(s, at + 1, 3)
    if end >= at + LONGEST or end < at + 4: return broken(r, Wrong)
    if end > len(s): return r.with(state = r.state.with(message = s[at:]))
    return answers(answer(r, s[at:end], end == len(s), trusted, now), s, end, trusted, now)

def content(r: Result, kind: int, data: bytes, trusted: list[x509.Cert], now: int) -> Result:
    t = r.state
    if kind == GREETING and data != "": return answers(r.with(state = t.with(message = "")), t.message + data, 0, trusted, now)
    if t.message != "": return broken(r, Wrong)
    if kind == ALERT: return r.with(state = t.with(stage = Closed)) if data == [1, 0] and t.stage is Open else broken(r, Refused)
    return r.with(data = r.data + data) if kind == DATA and t.stage is Open else broken(r, Wrong)

# Old equipment on the way may want to see a record of kind 20, which says nothing.
def record(r: Result, whole: bytes, trusted: list[x509.Cert], now: int) -> Result:
    t = r.state
    if whole[0] == 20 and whole[5:] == [1] and not (t.stage is Open): return r
    if t.stage is Hello: return content(r, whole[0], whole[5:], trusted, now)
    if whole[0] != DATA or len(whole) > PIECE + 261: return broken(r, Wrong)
    if t.theirs.count >= LIMIT: return broken(r, Worn)
    match unwrapped(t.theirs, whole):
        case None: return broken(r, Forged)
        case Is(kind, data): return content(r.with(state = t.with(theirs = used(t.theirs))), kind, data, trusted, now)

# The records that s has from at on. The start of one is kept.
def records(r: Result, s: bytes, at: int, trusted: list[x509.Cert], now: int) -> Result:
    decreases len(s) - at
    if is_over(r.state.stage) or at < 0: return r
    if at + 5 > len(s): return r.with(state = r.state.with(input = s[at:]))
    end = at + 5 + number(s, at + 3, 2)
    if end > len(s) or end < at + 5: return r.with(state = r.state.with(input = s[at:]))
    return records(record(r, s[at:end], trusted, now), s, end, trusted, now)

# trusted are the certificates to rely on and now is the time in seconds since 1970.
spec receive(t: Tls, more: bytes, trusted: list[x509.Cert], now: int) -> r: Result:
    require is_sound(t)
    return records(Result(t.with(input = ""), "", ""), t.input + more, 0, trusted, now)

type Sent(state: Tls, reply: bytes)

# The records that carry the first n pieces of data.
def pieces(s: Side, data: bytes, n: int) -> bytes:
    decreases n
    if n <= 0: return ""
    return pieces(s, data, n - 1) + wrapped(s.with(count = s.count + n - 1), DATA, data[PIECE * (n - 1):PIECE * n])

spec send(t: Tls, data: bytes) -> r: Sent:
    require is_sound(t) and t.stage is Open
    n = (len(data) + PIECE - 1) // PIECE
    if t.ours.count + n > LIMIT: return Sent(t.with(stage = Broken(Worn)), "")
    return Sent(t.with(ours = t.ours.with(count = t.ours.count + n)), pieces(t.ours, data, n))

# Tells the server that no more comes.
spec finish_sending(t: Tls) -> r: Sent:
    require is_sound(t) and t.stage is Open
    if t.ours.count >= LIMIT: return Sent(t.with(stage = Broken(Worn)), "")
    return Sent(t.with(stage = Closed, ours = used(t.ours)), wrapped(t.ours, ALERT, [1, 0]))

law stays_sound(t: Tls, more: bytes, trusted: list[x509.Cert], now: int):
    require is_sound(t) and all(0 <= b < 256 for b in t.input + more)
    check is_sound(receive(t, more, trusted, now).state)

# No data is given out before the server has shown who it is.
law no_data_too_early(t: Tls, more: bytes, trusted: list[x509.Cert], now: int):
    require is_sound(t) and not is_over(t.stage) and t.stage is Hello
    after = receive(t, more, trusted, now)
    check after.data == "" or after.state.key != x509.Other
