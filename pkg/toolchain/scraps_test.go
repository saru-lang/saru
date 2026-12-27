package toolchain

import (
	"encoding/hex"
	"encoding/pem"
	"fmt"
	"math/rand"
	"net/netip"
	"net/url"
	"path/filepath"
	"strings"
	"testing"
)

const scraps = `use std::encoding::hex
use std::encoding::pem
use std::net::netip
use std::net::url
use std::path
use std::strings

fn put(mut out: bytes, kind: bytes, data: Option[bytes]):
    out.append(kind)
    match data:
        case None:
            out.append("none")
        case Some(s):
            out.append(s)
    out.push('\n')

fn address(mut out: bytes, s: bytes):
    a = netip.parse(s)
    if a is None:
        out.append("no address\n")
        return
    match netip.next(a.value):
        case None:
            put(mut out, "next ", None)
        case Some(b):
            put(mut out, "next ", Some(netip.format(b)))
    match netip.prev(a.value):
        case None:
            put(mut out, "prev ", None)
        case Some(b):
            put(mut out, "prev ", Some(netip.format(b)))
    put(mut out, "plain ", Some(netip.format(netip.plain(a.value))))
    out.push('1' if netip.isLoopback(a.value) else '0')
    out.push('1' if netip.isPrivate(a.value) else '0')
    out.push('1' if netip.isLinkLocal(a.value) else '0')
    out.push('1' if netip.isMulticast(a.value) else '0')
    out.push('1' if netip.isUnspecified(a.value) else '0')
    out.push('\n')

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    lines = strings.split(s, '\n')
    for i in range(len(lines)):
        words = strings.split(lines[i], ' ')
        if len(words) == 2 and words[0] == "ip":
            address(mut out, words[1])
        if len(words) == 3 and words[0] == "rel":
            put(mut out, "rel ", path.relative(words[1], words[2]))
        if len(words) == 3 and words[0] == "url":
            u = url.parse(words[1])
            if u is Some and url.isClean(words[2]) and not strings.contains(words[2], "?") and not strings.contains(words[2], "#"):
                below = url.below(u.value, words[2])
                put(mut out, "url ", Some(url.format(below)))
    for i in range(140):
        if i <= len(s):
            out.append(hex.dump(s[:i]))
            out.append(pem.encode(s[:i], "SOME DATA"))
    return out
`

func TestScrapsAreThoseOfGo(t *testing.T) {
	t.Parallel()
	var in, want strings.Builder
	for _, s := range []string{
		"0.0.0.0", "255.255.255.255", "127.0.0.1", "127.255.255.255", "128.0.0.0", "10.1.255.255", "172.15.0.0",
		"172.16.0.0", "172.31.255.255", "172.32.0.0", "192.168.3.4", "192.169.0.0", "169.254.7.7", "224.0.0.1",
		"239.255.255.255", "240.0.0.0", "::", "::1", "::2", "::ffff:10.0.0.1", "::ffff:127.0.0.1", "::ffff:224.0.0.9",
		"::ffff:0.0.0.0", "fc00::", "fdff::1", "fe00::1", "fe80::1", "febf::ffff", "fec0::", "ff02::1", "2001:db8::ffff:ffff",
		"ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff", "fe7f:ffff:ffff:ffff:ffff:ffff:ffff:ffff",
	} {
		a := netip.MustParseAddr(s)
		fmt.Fprintln(&in, "ip", s)
		for _, b := range []struct {
			name string
			addr netip.Addr
		}{{"next", a.Next()}, {"prev", a.Prev()}, {"plain", a.Unmap()}} {
			if b.addr.IsValid() {
				fmt.Fprintln(&want, b.name, b.addr)
			} else {
				fmt.Fprintln(&want, b.name, "none")
			}
		}
		for _, is := range []bool{a.IsLoopback(), a.IsPrivate(), a.IsLinkLocalUnicast(), a.IsMulticast(), a.IsUnspecified()} {
			fmt.Fprint(&want, map[bool]int{true: 1}[is])
		}
		fmt.Fprintln(&want)
	}
	r := rand.New(rand.NewSource(3))
	some := func() string {
		var parts []string
		for range r.Intn(5) {
			parts = append(parts, []string{"a", "b", "..", ".", "", "cc"}[r.Intn(6)])
		}
		return []string{"", "/"}[r.Intn(2)] + strings.Join(parts, "/")
	}
	for range 2000 {
		a, b := some(), some()
		fmt.Fprintln(&in, "rel", a, b)
		way, err := filepath.Rel(a, b)
		if err != nil {
			way = "none"
		}
		fmt.Fprintln(&want, "rel", way)
	}
	for range 2000 {
		base := "http://host:81" + strings.TrimRight("/"+strings.TrimLeft(some(), "/"), []string{"", "/"}[r.Intn(2)]) + []string{"", "?q=1#f"}[r.Intn(2)]
		way := some() + []string{"", "/", "%2F%20x"}[r.Intn(3)]
		u, err := url.Parse(base)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Fprintln(&in, "url", base, way)
		below := u.JoinPath(way)
		if below.Path == "" {
			below.Path = "/" // the same place, which Saru always writes in full
		}
		fmt.Fprintln(&want, "url", below)
	}
	data := []byte(in.String())
	for i := range 140 {
		want.WriteString(hex.Dump(data[:i]))
		want.Write(pem.EncodeToMemory(&pem.Block{Type: "SOME DATA", Bytes: data[:i]}))
	}
	alike(t, scraps, data, []byte(strings.TrimSuffix(want.String(), "\n")))
}
