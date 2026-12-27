package toolchain

import "testing"

// The examples are those of RFC 9562, in its appendices A and B. The other names of version 5
// are what Python's uuid module gives for them.
func TestUUIDsOfTheStandard(t *testing.T) {
	t.Parallel()
	const spec = "fn run(n: int) -> bytes:\n    require n == 7\n    ensure true\n"
	const code = `use std::encoding::hex
use std::encoding::json
use std::sql
use std::sql::driver
use std::uuid

type Order(id: uuid.Id, before: Option[uuid.Id]) implements json.Coded, sql.Coded

fn unhex(s: bytes) -> bytes:
    match hex.decode(s):
        case Some(data): return data
        case None: return ""

fn made() -> string:
    ensure true
    mut out: string = ""
    chance = unhex("919108f752d103201bacf847db4148a8")
    if len(chance) == 16:
        out.append(f"{uuid.fromChance(chance)}\n")
    more = unhex("18c4dc0c0c07398f")
    if len(more) == 8:
        out.append(f"{uuid.fromTime(1645557742000 * 4096 + 0xcc3, more)}\n")
    out.append(f"{uuid.newV5(uuid.dnsSpace, "www.example.com")}\n")
    out.append(f"{uuid.newV5(uuid.urlSpace, "https://www.example.com/")}\n")
    out.append(f"{uuid.newV5(uuid.oidSpace, "1.3.6.1")}\n")
    out.append(f"{uuid.newV5(uuid.x500Space, "cn=John Doe")}\n")
    return out

fn versions() -> string:
    ensure true
    mut out: string = ""
    for s in ["C232AB00-9414-11EC-B3C8-9F6BDECED846", "000003e8-9414-21ec-b300-9f6bdeced846", "5df41881-3aed-3515-88a7-2f4a814cf09e", "919108f7-52d1-4320-9bac-f847db4148a8", "2ed6657d-e927-568b-95e1-2665a8aea6a2", "1EC9414C-232A-6B00-B3C8-9F6BDECED846", "017F22E2-79B0-7CC3-98C4-DC0C0C07398F", "2489E9AD-2EE2-8E00-8EC9-32D5F69181C0", "ffffffff-ffff-ffff-ffff-ffffffffffff", "2489E9AD"]:
        match uuid.parse(s):
            case Some(id): out.append(f"{id.version()} {id.text().bytes == s.toLowerAscii().bytes}, ")
            case None: out.append("none\n")
    return out

fn kept(a: uuid.Id, b: uuid.Id) -> string:
    ensure true
    mut out: string = ""
    mut seen: Map[uuid.Id, string] = {a: "a"}
    seen.put(b, "b")
    out.append(f"{seen.getOr(b, "none")} {a < b} {b < a} {min(a, b) == b}\n")
    text = json.encode(Order(a, None))
    out.append(f"{text}\n")
    match json.decode[Order](text):
        case Ok(o): out.append(f"{o.id == a} {o.before is None}\n")
        case Err(_): out.append("not read\n")
    match json.decode[Order]("{\"id\": \"5\"}"):
        case Ok(_): out.append("read\n")
        case Err(why): out.append(f"{why.text()}\n")
    names: List[bytes] = ["id", "before"]
    match sql.decodeRow[Order](names, [driver.Text(a.text().toBytes()), driver.Blob(b.toBytes())]):
        case Ok(o): out.append(f"{o.id == a} {o.before == Some(b)}\n")
        case Err(why): out.append(f"{why.text()}\n")
    match sql.decodeRow[Order](names, [driver.Blob("short"), driver.Null]):
        case Ok(_): out.append("read\n")
        case Err(why): out.append(f"{why.text()}\n")
    return out

impl run(n: int) -> bytes:
    return f"{made()}{versions()}{kept(uuid.dnsSpace, uuid.newV5(uuid.dnsSpace, "www.example.com"))}"
`
	const wanted = "is not a UUID such as f81d4fae-7dec-11d0-a765-00a0c91e6bf6\n"
	runsAlike(t, spec, code, "919108f7-52d1-4320-9bac-f847db4148a8\n017f22e2-79b0-7cc3-98c4-dc0c0c07398f\n2ed6657d-e927-568b-95e1-2665a8aea6a2\n"+
		"3d3ed9d2-aa3d-5fa6-90e8-ed662e90f559\n1447fa61-5277-5fef-a9b3-fbc6e44f4af3\n6b28d549-d26e-5bfc-ae5e-9a39af63dc3f\n"+
		"1 true, 2 true, 3 true, 4 true, 5 true, 6 true, 7 true, 8 true, 15 true, none\n"+
		"b false true true\n"+
		`{"id":"6ba7b810-9dad-11d1-80b4-00c04fd430c8"}`+"\ntrue true\nat 7: id "+wanted+"true true\nid "+wanted)
}

// What is made by chance and by the clock differs each time, and a program finds the time in
// the first bytes of version 7.
func TestUUIDsAreNew(t *testing.T) {
	t.Parallel()
	exe := program(t, `use std::encoding::binary
use std::time
use std::uuid

fn since(id: uuid.Id) -> int:
    head = id.toBytes()
    if len(head) != 16:
        return -1
    ms = binary.readBig32(head, 0) * 65536 + binary.readBig16(head, 4)
    return time.now().toUnix(time.millisecond) - ms

impl f(s: bytes) -> bytes:
    mut seen: Set[uuid.Id] = Set.new()
    mut makes = uuid.Generator.new()
    mut last = uuid.newV4()
    for i in range(3000):
        a = uuid.newV4()
        b = uuid.newV7()
        late = since(b)
        if not 0 <= late < 5000:
            return "another time"
        match makes.next():
            case Some(c):
                if i > 0 and not last < c:
                    return "out of order"
                last = c
                _ = seen.add(c)
            case None:
                return "no more"
        if a.version() != 4 or b.version() != 7 or last.version() != 7:
            return "another version"
        _ = seen.add(a)
        _ = seen.add(b)
    return "all new" if len(seen) == 9000 else "twice"
`, bytesToBytes, "f")
	in := fileOf(t, nil)
	if got, err := output(t, exe, in); err != nil || got != "all new" {
		t.Errorf("%q, %v", got, err)
	}
}
