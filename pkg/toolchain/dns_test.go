package toolchain

import (
	"encoding/binary"
	"net"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"
)

const asksServers = `use std::errors
use std::net
use std::net::dns
use std::net::ip
use std::strconv
use std::strings
use std::time

fn show(mut out: bytes, r: dns.Record):
    ensure true
    match r:
        case dns.Address(ip):
            out.append(net.Address(ip.clone(), 1).text())
        case dns.Name(name):
            out.append(name)
        case dns.MailServer(preference, name):
            out.append(f"{preference} {name}")
        case dns.Service(priority, weight, port, name):
            out.append(f"{priority} {weight} {port} {name}")
        case dns.Text(value):
            out.append(value)

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    port = strconv.parseInt(s, 10)
    if port is Err or not 0 < port.value < 65536:
        return out
    server = net.Address([127, 0, 0, 1], port.value)
    kinds = [dns.V4, dns.V6, dns.Alias, dns.Host, dns.Mail, dns.Servers, dns.Services, dns.Texts]
    for name in ["example.org", "long.example.org", "none.example.org", "no.example.org", "bad.example.org", "loop.example.org", "silent.example.org", "a..b"]:
        for kind in kinds:
            out.append(name)
            out.append(": ")
            match dns.ask(server, name, kind, 300 * time.millisecond):
                case Ok(found):
                    for r in found:
                        show(mut out, r)
                        out.push(';')
                case Err(why):
                    out.append(why.text())
            out.push('\n')
            if name != "example.org":
                break
    out.append(dns.reverseName([1, 2, 30, 255]))
    out.push('\n')
    match ip.parse("2001:db8::567:89ab"):
        case Some(ip):
            if len(ip) == 16:
                out.append(dns.reverseName(ip))
        case None:
            pass
    return out
`

// serverSays replies to a question as a name server does, or gives nothing.
func serverSays(q []byte, stream bool) []byte {
	name := q[12 : len(q)-4]
	kind := binary.BigEndian.Uint16(q[len(q)-4:])
	first := string(name[1 : 1+name[0]])
	reply := append([]byte{}, q...)
	reply[2], reply[3] = 0x81, 0x80
	here := []byte{0xc0, 12} // the name asked for
	record := func(kind uint16, data []byte) {
		reply = append(append(reply, here...), byte(kind>>8), byte(kind), 0, 1, 0, 0, 0, 60, byte(len(data)>>8), byte(len(data)))
		reply = append(reply, data...)
		reply[7]++
	}
	with := func(front []byte, label string) []byte {
		return append(append(append(front, byte(len(label))), label...), here...)
	}
	switch first {
	case "silent":
		return nil
	case "none":
		reply[3] = 0x83
		return reply
	case "no":
		reply[3] = 0x85
		return reply
	case "bad":
		record(kind, []byte{1, 2, 3})
		return reply
	case "loop":
		here = []byte{0xc0, byte(len(q))}
		record(1, []byte{1, 2, 3, 4})
		return reply
	case "long":
		if !stream {
			reply[2] |= 2
			return reply
		}
		for i := range 200 {
			record(1, []byte{10, 0, 0, byte(i)})
		}
		return reply
	}
	record(5, with(nil, "other")) // is left out unless it is asked for
	switch kind {
	case 1:
		record(1, []byte{192, 0, 2, 7})
		record(1, []byte{192, 0, 2, 8})
	case 28:
		record(28, net.ParseIP("2001:db8::1"))
	case 12, 2:
		record(kind, with(nil, "ns1"))
	case 15:
		record(15, with([]byte{0, 10}, "mail"))
		record(15, []byte{1, 0, 0})
	case 33:
		record(33, with([]byte{0, 1, 0, 2, 1, 187}, "imap"))
	case 16:
		record(16, []byte("\x05v=spf\x03 -a"))
		record(16, nil)
	}
	return reply
}

func TestNameServersAreAsked(t *testing.T) {
	l, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	_, port, _ := net.SplitHostPort(l.Addr().String())
	p, err := net.ListenPacket("udp4", "127.0.0.1:"+port)
	if err != nil {
		t.Fatal(err)
	}
	defer p.Close()
	go func() {
		buf := make([]byte, 4096)
		for {
			n, from, err := p.ReadFrom(buf)
			if err != nil {
				return
			}
			if r := serverSays(buf[:n], false); r != nil {
				p.WriteTo([]byte("something else that nobody asked for"), from)
				p.WriteTo(r, from)
			}
		}
	}()
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			c.SetDeadline(time.Now().Add(5 * time.Second))
			buf := make([]byte, 4096)
			if n, err := c.Read(buf); err == nil && n > 14 {
				r := serverSays(buf[2:n], true)
				c.Write(append([]byte{byte(len(r) >> 8), byte(len(r))}, r...))
			}
			c.Close()
		}
	}()
	var long strings.Builder
	for i := range 200 {
		long.WriteString("10.0.0." + strconv.Itoa(i) + ":1;")
	}
	want := `example.org: 192.0.2.7:1;192.0.2.8:1;
example.org: [2001:db8::1]:1;
example.org: other.example.org;
example.org: ns1.example.org;
example.org: 10 mail.example.org;256 ;
example.org: ns1.example.org;
example.org: 1 2 443 imap.example.org;
example.org: v=spf -a;;
long.example.org: ` + long.String() + `
none.example.org: ERR
no.example.org: ERR
bad.example.org: ERR
loop.example.org: 1.2.3.4:1;
silent.example.org: ERR
a..b: ERR
255.30.2.1.in-addr.arpa
b.a.9.8.7.6.5.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.8.b.d.0.1.0.0.2.ip6.arpa`
	in := filepath.Join(t.TempDir(), "in")
	os.WriteFile(in, []byte(port), 0o644)
	out, err := output(t, program(t, asksServers, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), in)
	if err != nil {
		t.Fatal(err, out)
	}
	for i, line := range strings.Split(strings.TrimSpace(out), "\n") {
		w := strings.Split(want, "\n")[i]
		if before, is := strings.CutSuffix(w, "ERR"); is {
			why := map[string]string{"none": "host", "no.e": "refus", "bad.": "broken", "sile": "too long", "a..b": "no sense"}[w[:4]]
			if !strings.HasPrefix(line, before) || !strings.Contains(line, why) {
				t.Errorf("%s, not %s", line, why)
			}
		} else if line != w {
			t.Errorf("%s, not %s", line, w)
		}
	}
}
