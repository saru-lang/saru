# Certificates, after RFC 5280, as far as a client needs them to know whom it
# is talking to: reading one, and following a chain of them to one it trusts.

use std.crypto.ecdsa
use std.crypto.rsa
use std.crypto.sha256
use std.crypto.sha512
use std.encoding.asn1
use std.encoding.pem
use std.net.url
use std.strconv
use std.strings

type Key = Rsa(key: rsa.Key) | Ec(kind: ecdsa.Kind, point: bytes) | Other

# How the issuer signed: with which kind of key, and the size of the digest.
type Signing = ByRsa(digest: int) | ByEc(digest: int) | ByOther

# signed is the part that the signature is for. The names of the issuer and the
# subject are compared but not read. Times are in seconds since 1970. depth is
# how many authorities may stand between this one and the last certificate, or
# -1 if that is not limited.
type Cert(signed: bytes, signing: Signing, signature: bytes, issuer: bytes, subject: bytes, since: int, until: int,
    key: Key, hosts: list[bytes], is_authority: bool, depth: int, may_certify: bool, may_sign: bool, may_serve: bool,
    has_unknown: bool)
type Read = Good(cert: Cert) | Bad

# The items within an item of this kind, or none if it is no such item.
def parts(s: bytes, kind: int) -> list[asn1.Item]:
    match asn1.within(s, kind):
        case All(items): return items
        case Broken: return []

# Days since 1970 in the calendar of today. A year is counted from March on, so
# that the day that some years have more is its last.
def days(year: int, month: int, day: int) -> int:
    y = year - 1 if month <= 2 else year
    return 365 * y + y // 4 - y // 100 + y // 400 + (153 * ((month + 9) % 12) + 2) // 5 + day - 719469

# The number that two digits give.
def pair(s: bytes, at: int) -> int:
    return 10 * (s[at] - '0') + s[at + 1] - '0'

# The time that YYMMDDHHMMSSZ says, where the years are 1950 to 2049, or
# YYYYMMDDHHMMSSZ. It is -1 if it is wrong or before 1970.
def seconds(t: asn1.Item) -> int:
    s = t.body
    at = 2 if t.kind == 0x17 else 4
    if t.kind != 0x17 and t.kind != 0x18 or len(s) != at + 11 or s[at + 10] != 'Z' or not strconv.is_number(s[:at + 10]): return -1
    year = pair(s, 0) * 100 + pair(s, 2) if at == 4 else pair(s, 0) + (1900 if pair(s, 0) >= 50 else 2000)
    month = pair(s, at)
    day = pair(s, at + 2)
    if year < 1970 or not 1 <= month <= 12 or not 1 <= day <= 31: return -1
    if pair(s, at + 4) > 23 or pair(s, at + 6) > 59 or pair(s, at + 8) > 59: return -1
    return 86400 * days(year, month, day) + 3600 * pair(s, at + 4) + 60 * pair(s, at + 6) + pair(s, at + 8)

# Names of algorithms and curves.
const RSA = "\x2a\x86\x48\x86\xf7\x0d\x01\x01"                # ends with 1 for a key
const EC_KEY = "\x2a\x86\x48\xce\x3d\x02\x01"
const EC_SIGNED = "\x2a\x86\x48\xce\x3d\x04\x03"
const P256 = "\x2a\x86\x48\xce\x3d\x03\x01\x07"
const P384 = "\x2b\x81\x04\x00\x22"

def signing_of(algorithm: bytes) -> Signing:
    p = parts(algorithm, asn1.ROW)
    if len(p) == 0 or p[0].kind != asn1.NAME: return ByOther
    name = p[0].body
    if name == RSA + [11]: return ByRsa(32)
    if name == RSA + [12]: return ByRsa(48)
    if name == RSA + [13]: return ByRsa(64)
    if name == EC_SIGNED + [2]: return ByEc(32)
    if name == EC_SIGNED + [3]: return ByEc(48)
    if name == EC_SIGNED + [4]: return ByEc(64)
    return ByOther

# A number of DER without the zero that keeps it from being taken for one below zero.
def bare(s: bytes) -> bytes:
    return s[1:] if len(s) > 1 and s[0] == 0 else s

def key_of(info: bytes) -> Key:
    p = parts(info, asn1.ROW)
    if len(p) != 2 or p[1].kind != asn1.BITS or len(p[1].body) == 0 or p[1].body[0] != 0: return Other
    kind = parts(p[0].whole, asn1.ROW)
    if len(kind) != 2 or kind[0].kind != asn1.NAME: return Other
    if kind[0].body == RSA + [1]:
        k = parts(p[1].body[1:], asn1.ROW)
        if len(k) != 2 or k[0].kind != asn1.NUMBER or k[1].kind != asn1.NUMBER: return Other
        return Rsa(rsa.Key(bare(k[0].body), bare(k[1].body)))
    if kind[0].body == EC_KEY and kind[1].body == P256: return Ec(ecdsa.P256, p[1].body[1:])
    if kind[0].body == EC_KEY and kind[1].body == P384: return Ec(ecdsa.P384, p[1].body[1:])
    return Other

type Extension(name: bytes, critical: bool, value: bytes)

# A name, whether it must not be overlooked, which may be left out, and a value.
def is_extension(s: bytes) -> bool:
    p = parts(s, asn1.ROW)
    return (len(p) == 2 or len(p) == 3 and p[1].kind == 0x01 and len(p[1].body) == 1)
        and p[0].kind == asn1.NAME and p[len(p) - 1].kind == asn1.BYTES

def extension(s: bytes) -> Extension:
    p = parts(s, asn1.ROW)
    return Extension(p[0].body, len(p) == 3 and p[1].body != [0], p[len(p) - 1].body)

const USAGE = "\x55\x1d\x0f"
const HOSTS = "\x55\x1d\x11"
const AUTHORITY = "\x55\x1d\x13"
const LIMITS = "\x55\x1d\x1e"
const POLICIES = "\x55\x1d\x20"
const PURPOSES = "\x55\x1d\x25"

# The value of the first extension with this name from i on, or "".
def value_of(list_of: list[Extension], name: bytes, i: int) -> bytes:
    decreases len(list_of) - i
    if i < 0 or i >= len(list_of): return ""
    return list_of[i].value if list_of[i].name == name else value_of(list_of, name, i + 1)

# Without the extension a key may be used for all. Otherwise the first byte of
# its bits says for what.
def allows(usage: bytes, use_of: int) -> bool:
    if usage == "": return True
    match asn1.items(usage):
        case Broken: return False
        case All(p): return len(p) == 1 and p[0].kind == asn1.BITS and len(p[0].body) >= 2 and p[0].body[1] & use_of != 0

def allows_serving(purposes: bytes) -> bool:
    return purposes == "" or any(p.kind == asn1.NAME and (p.body == "\x2b\x06\x01\x05\x05\x07\x03\x01" or p.body == "\x55\x1d\x25\x00")
        for p in parts(purposes, asn1.ROW))

# What is not understood must not be overlooked if the issuer says so. Limits
# on the names that an authority may certify are never overlooked.
def is_unknown(e: Extension) -> bool:
    return e.name == LIMITS or e.critical
        and not (e.name == USAGE or e.name == HOSTS or e.name == AUTHORITY or e.name == POLICIES or e.name == PURPOSES)

def is_flag(p: list[asn1.Item]) -> bool:
    return len(p) > 0 and p[0].kind == 0x01 and len(p[0].body) == 1 and p[0].body[0] != 0

# The items of the extensions, which are the last field, in two wrappings.
def extension_items(fields: list[asn1.Item]) -> list[asn1.Item]:
    last = fields[len(fields) - 1]
    outer = parts(last.whole, 0xa3)
    return parts(outer[0].whole, asn1.ROW) if len(outer) == 1 else []

def cert_of(outer: list[asn1.Item], fields: list[asn1.Item], at: int, since: int, until: int) -> Cert:
    es = [extension(e.whole) for e in extension_items(fields)]
    limits = parts(value_of(es, AUTHORITY, 0), asn1.ROW)
    depth = limits[1].body[0] if len(limits) == 2 and limits[1].kind == asn1.NUMBER and len(limits[1].body) == 1 else -1
    return Cert(outer[0].whole, signing_of(outer[1].whole), outer[2].body[1:], fields[at + 2].whole, fields[at + 4].whole, since, until,
        key_of(fields[at + 5].whole),
        [strings.to_lower(h.body) for h in parts(value_of(es, HOSTS, 0), asn1.ROW) if h.kind == 0x82],
        is_flag(limits), depth, allows(value_of(es, USAGE, 0), 0x04), allows(value_of(es, USAGE, 0), 0x80),
        allows_serving(value_of(es, PURPOSES, 0)), any(is_unknown(e) for e in es))

# A certificate is what is signed, how, and the signature. What is signed has
# a version, which the oldest leave out, a number, how it is signed once more,
# the issuer, two times, the subject, its key, and more that may be left out.
spec read(s: bytes) -> Read:
    outer = parts(s, asn1.ROW)
    if len(outer) != 3 or outer[2].kind != asn1.BITS or len(outer[2].body) == 0 or outer[2].body[0] != 0: return Bad
    fields = parts(outer[0].whole, asn1.ROW)
    at = 1 if len(fields) > 0 and fields[0].kind == 0xa0 else 0
    if len(fields) < at + 6 or fields[at + 1].whole != outer[1].whole: return Bad
    times = parts(fields[at + 3].whole, asn1.ROW)
    if len(times) != 2 or seconds(times[0]) < 0 or seconds(times[1]) < 0: return Bad
    if not all(is_extension(e.whole) for e in extension_items(fields)): return Bad
    return Good(cert_of(outer, fields, at, seconds(times[0]), seconds(times[1])))

# Those of the first n that can be read.
def good(certs: list[bytes], n: int) -> list[Cert]:
    decreases n
    if n <= 0: return []
    match read(certs[n - 1]):
        case Good(c): return good(certs, n - 1) + [c]
        case Bad: return good(certs, n - 1)

# The certificates in a file such as /etc/ssl/cert.pem that can be read.
spec read_all(file: bytes) -> list[Cert]:
    blocks = pem.read(file, "CERTIFICATE")
    return good(blocks, len(blocks))

def digest(data: bytes, size_of: int) -> bytes:
    if size_of == 32: return sha256.sha256(data)
    return sha512.sha384(data) if size_of == 48 else sha512.sha512(data)

# Whether the owner of an elliptic key made the signature, which is two numbers in DER.
def is_ec_signed(kind: ecdsa.Kind, point: bytes, digest_of: bytes, signature: bytes) -> bool:
    p = parts(signature, asn1.ROW)
    return len(p) == 2 and p[0].kind == asn1.NUMBER and p[1].kind == asn1.NUMBER
        and 0 < len(p[0].body) <= 100 and 0 < len(p[1].body) <= 100 and p[0].body[0] < 128 and p[1].body[0] < 128
        and ecdsa.verify(kind, point, digest_of, p[0].body, p[1].body)

# Whether c was issued by the owner of the key, whose name is subject.
def is_issued(c: Cert, subject: bytes, key: Key) -> bool:
    if c.issuer != subject: return False
    match key:
        case Rsa(k):
            match c.signing:
                case ByRsa(n): return rsa.verify(k, digest(c.signed, n), c.signature)
                case _: return False
        case Ec(kind, point):
            match c.signing:
                case ByEc(n): return is_ec_signed(kind, point, digest(c.signed, n), c.signature)
                case _: return False
        case Other: return False

def is_valid(c: Cert, now: int) -> bool:
    return c.since <= now <= c.until

# Whether c may be the issuer of a certificate below which there are more others.
def may_issue(c: Cert, more: int, now: int) -> bool:
    return c.is_authority and c.may_certify and c.may_serve and not c.has_unknown and is_valid(c, now) and (c.depth < 0 or more <= c.depth)

# Whether certificate i was issued by one that is trusted, or by the next one
# in the list, for which the same is true.
def is_backed(certs: list[Cert], i: int, trusted: list[Cert], now: int) -> bool:
    decreases len(certs) - i
    if i < 0 or i >= len(certs): return False
    if any(is_valid(t, now) and is_issued(certs[i], t.subject, t.key) for t in trusted): return True
    return i + 1 < len(certs) and may_issue(certs[i + 1], i, now)
        and is_issued(certs[i], certs[i + 1].subject, certs[i + 1].key) and is_backed(certs, i + 1, trusted, now)

# "*.example.com" stands for one more word before ".example.com".
def is_host(name: bytes, host: bytes) -> bool:
    if name[:2] != "*.": return name == host and host != ""
    dot = url.find(host, '.', 0)
    return 0 < dot < len(host) and host[dot + 1:] == name[2:] and '.' in name[2:]

type Verdict = Trusted(key: Key)
    | Unreadable
    | WrongHost
    | Expired       # or not valid yet
    | Unfit         # not made for a server
    | Unknown       # by none that is trusted

# Whether the certificates that a server sent, its own first, show that it is
# the host, whose name is in small letters. If so, its key is given. An
# address in place of a name is never found.
spec judge(host: bytes, sent: list[bytes], trusted: list[Cert], now: int) -> Verdict:
    certs = good(sent, len(sent))
    if not 1 <= len(sent) <= 10 or len(certs) < len(sent): return Unreadable
    own = certs[0]
    if not any(is_host(name, host) for name in own.hosts): return WrongHost
    if not is_valid(own, now): return Expired
    if not own.may_sign or not own.may_serve or own.has_unknown: return Unfit
    return Trusted(own.key) if is_backed(certs, 0, trusted, now) else Unknown
