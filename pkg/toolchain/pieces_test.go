package toolchain

import (
	"bytes"
	"crypto/rand"
	"crypto/rsa"
	"crypto/sha256"
	"encoding/csv"
	"errors"
	"fmt"
	"net"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
)

const rowByRow = `use std::encoding::csv

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut left: bytes = []
    mut at = 0
    mut size = 1
    while at < len(s):
        invariant 0 <= at and 1 <= size <= 17
        decreases len(s) - at
        end = at + size if at + size < len(s) else len(s)
        left.append(s[at:end])
        at = end
        size = size % 17 + 1
        whole = csv.wholeRows(left).clone()
        match csv.parse(whole, ','):
            case Ok(rows):
                out.append(csv.format(rows, ','))
            case Err(_):
                out.append("bad\n")
        left = left[len(whole):].clone()
    match csv.parse(left, ','):
        case Ok(rows):
            out.append(csv.format(rows, ','))
        case Err(_):
            out.append("bad\n")
    return out
`

func TestTablesInPieces(t *testing.T) {
	t.Parallel()
	var in, want bytes.Buffer
	w := csv.NewWriter(&want)
	for i := range 500 {
		row := []string{fmt.Sprint(i), []string{"plain", "a \"quote\"", "two\nlines", ",\"\n\"\"", ""}[i%5], "end"}
		if err := w.Write(row); err != nil {
			t.Fatal(err)
		}
	}
	w.Flush()
	in.Write(want.Bytes())
	alike(t, rowByRow, in.Bytes(), bytes.TrimSuffix(want.Bytes(), []byte("\n")))
}

const hidden = `use std::crypto::rsa
use std::encoding::hex

fn some(word: bytes) -> bytes:
    ensure true
    match hex.decode(word):
        case Some(b):
            return b
        case None:
            return []

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    w = s.words()
    if len(w) < 7:
        return out
    k = rsa.PrivateKey(rsa.PublicKey(some(w[0]), some(w[1])), some(w[2]), some(w[3]), some(w[4]), some(w[5]), some(w[6]))
    for word in w[7:]:
        match k.decrypt(some(word), "label"):
            case Some(found):
                out.append(hex.encode(found.message))
                match k.public.encrypt(found.message, "label"):
                    case Some(again):
                        out.push(' ')
                        out.append(hex.encode(again))
                    case None:
                        out.append(" none")
            case None:
                out.append("none")
        out.push('\n')
    match k.public.encrypt(some(w[0]), ""):
        case Some(_):
            out.append("too much")
        case None:
            out.append("no room")
    return out
`

func TestMessagesHiddenWithRSA(t *testing.T) {
	t.Parallel()
	inEachWay(t, hidden, bytesToBytes, "f", messagesHiddenWithRSA)
}

func messagesHiddenWithRSA(t *testing.T, exe string) {
	k, err := rsa.GenerateKey(rand.Reader, 2048)
	if err != nil {
		t.Fatal(err)
	}
	words := []string{fmt.Sprintf("%x", k.N), "010001"}
	for _, n := range []fmt.Formatter{k.Primes[0], k.Primes[1], k.Precomputed.Dp, k.Precomputed.Dq, k.Precomputed.Qinv} {
		words = append(words, fmt.Sprintf("%0256x", n))
	}
	messages := [][]byte{nil, []byte("a"), {0, 0, 1, 0}, bytes.Repeat([]byte{7}, 256-66), bytes.Repeat([]byte{1}, 32)}
	hide := func(m []byte, label string) []byte {
		c, err := rsa.EncryptOAEP(sha256.New(), rand.Reader, &k.PublicKey, m, []byte(label))
		if err != nil {
			t.Fatal(err)
		}
		return c
	}
	for _, m := range messages {
		words = append(words, fmt.Sprintf("%x", hide(m, "label")))
	}
	changed := hide([]byte("x"), "label")
	changed[100] ^= 1
	for _, c := range [][]byte{changed, hide([]byte("x"), "other"), bytes.Repeat([]byte{255}, 256), make([]byte, 256), {1}} {
		words = append(words, fmt.Sprintf("%x", c))
	}
	in := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(in, []byte(strings.Join(words, "\n")), 0o600); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, in)
	if err != nil {
		t.Fatal(err, out)
	}
	lines := strings.Split(strings.TrimSuffix(out, "\n"), "\n")
	if len(lines) != 11 || lines[10] != "no room" {
		t.Fatalf("%q", lines)
	}
	for i, line := range lines[:10] {
		if i >= len(messages) {
			if line != "none" {
				t.Errorf("%d: %s", i, line)
			}
			continue
		}
		m, c, _ := strings.Cut(line, " ")
		var again []byte
		if _, err := fmt.Sscanf(c, "%x", &again); err != nil {
			t.Fatal(err)
		}
		back, err := rsa.DecryptOAEP(sha256.New(), nil, k, again, []byte("label"))
		if m != fmt.Sprintf("%x", messages[i]) || err != nil || !bytes.Equal(back, messages[i]) {
			t.Errorf("%d: %s, %x, %v", i, m, back, err)
		}
	}
}

const groups = `use std::errors
use std::net
use std::net::ip
use std::time

fn heard(address: bytes, group: ip.Address, to: bytes) -> Result[bytes, errors.Problem]:
    ensure true
    mut l = try net.openDatagramSocket(address)
    try l.joinGroup(group)
    port = l.localAddress().port
    from = try net.openDatagramSocket(to)
    try from.sendTo("to all", net.Address(Some(group.clone()), port))
    l.setReadDeadline(time.now() + 2 * time.second)
    mut into: bytes = []
    into.reserve(100)
    _ = try l.receive(mut into)
    try l.leaveGroup(group)
    twice = l.leaveGroup(group)
    if twice is Ok:
        into.append(", and it left twice")
    return Ok(into)

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    match heard("0.0.0.0:0", ip.Address([239, 1, 2, 3]), "0.0.0.0:0"):
        case Ok(got):
            out.append(got)
        case Err(why):
            out.append(why.text())
    out.push('\n')
    match heard("[::]:0", ip.Address([0xff, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0x84]), "[::]:0"):
        case Ok(got):
            out.append(got)
        case Err(why):
            out.append(why.text())
    return out
`

func TestGroupsHearWhatIsSentToThem(t *testing.T) {
	// A machine of CI may have no way to any group, for Go as little as for Saru.
	c, err := net.ListenPacket("udp4", "0.0.0.0:0")
	if err != nil {
		t.Fatal(err)
	}
	_, err = c.WriteTo([]byte("to all"), &net.UDPAddr{IP: net.IPv4(239, 1, 2, 3), Port: 9})
	c.Close()
	if errors.Is(err, syscall.EHOSTUNREACH) || errors.Is(err, syscall.ENETUNREACH) {
		t.Skip("no network reaches a group: ", err)
	}
	in := filepath.Join(t.TempDir(), "in")
	os.WriteFile(in, nil, 0o644)
	out, err := output(t, program(t, groups, bytesToBytes, "f"), in)
	if err != nil {
		t.Fatal(err, out)
	}
	// For IPv6 it is up to the system whether it finds an interface.
	if !strings.HasPrefix(out, "to all\n") || strings.Contains(out, "twice") {
		t.Errorf("%q", out)
	}
}
