package toolchain

import (
	"bufio"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"encoding/base64"
	"fmt"
	"io"
	"net"
	"net/textproto"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// postman sends two messages to the port in s, of which the server refuses the
// first, and says what happened.
const postman = `use std::net::smtp
use std::time

fn note(mut out: bytes, what: bytes, r: Result[Void, smtp.Problem]):
    ensure true
    out.append(what)
    out.append(" ")
    match r:
        case Ok:
            out.append("ok")
        case Err(why):
            out.append(why.text())
    out.push('\n')

fn talk(mut out: bytes, move met: Result[smtp.Client, smtp.Problem]):
    ensure true
    match move met:
        case Ok(client):
            mut c = client
            if not c.isEncrypted():
                tls = c.startTls()
                note(mut out, "tls", tls)
            if c.isEncrypted() and c.hasExtension("AUTH", "PLAIN"):
                login = c.login("ann", "secret")
                note(mut out, "login", login)
            first = c.send("ann@example.com", ["bob@example.com", "nobody@example.com"], "one\r\n")
            note(mut out, "first", first)
            second = c.send("ann@example.com", ["bob@example.com"], "Subject: x\n\n.dot\n..\r\nlast")
            note(mut out, "second", second)
            quit = c.close()
            note(mut out, "quit", quit)
        case Err(why):
            out.append(why.text())

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) == 0:
        return out
    mut at: bytes = "localhost:"
    at.append(s[1:])
    if s[0] == 's':
        talk(mut out, smtp.connectSecure(at, "me.example", 3 * time.second))
    else:
        talk(mut out, smtp.connect(at, "me.example", 3 * time.second))
    return out
`

// mailbox is a server for one client. It gives all that it was told.
func mailbox(t *testing.T, l net.Listener, c *tls.Config, early string) string {
	raw, err := l.Accept()
	if err != nil {
		return err.Error()
	}
	defer raw.Close()
	raw.SetDeadline(time.Now().Add(10 * time.Second))
	conn, told := raw, ""
	r := textproto.NewReader(bufio.NewReader(conn))
	say := func(s string) { io.WriteString(conn, strings.ReplaceAll(s, "\n", "\r\n")+"\r\n") }
	say("220-welcome\n220 here")
	for {
		line, err := r.ReadLine()
		if err != nil {
			return told
		}
		told += line + "\n"
		word, _, _ := strings.Cut(line, " ")
		switch word {
		case "EHLO":
			say("250-localhost\n250-STARTTLS\n250 AUTH PLAIN LOGIN")
		case "STARTTLS":
			if early != "" {
				say("220 go\n" + early)
				continue
			}
			say("220 go")
			s := tls.Server(raw, c)
			if err := s.Handshake(); err != nil {
				return told + err.Error()
			}
			conn, r = s, textproto.NewReader(bufio.NewReader(s))
		case "AUTH":
			key, _ := base64.StdEncoding.DecodeString(strings.TrimPrefix(line, "AUTH PLAIN "))
			told += fmt.Sprintf("%q\n", key)
			say("235 come in")
		case "RCPT":
			if strings.Contains(line, "nobody") {
				say("550-no such\n550 mailbox")
			} else {
				say("250 ok")
			}
		case "DATA":
			say("354 go on")
			b, _ := r.ReadDotBytes()
			told += fmt.Sprintf("%q\n", b)
			say("250 taken")
		case "QUIT":
			say("221 bye")
			return told
		default:
			say("250 ok")
		}
	}
}

func TestMailIsSent(t *testing.T) {
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	ca := issue(t, key, nil, authority)
	config := &tls.Config{Certificates: []tls.Certificate{issue(t, key, &ca, func(*x509.Certificate) {})}, MinVersion: tls.VersionTLS13}
	trust(t, ca)
	exe := program(t, postman, bytesToBytes, "f")
	const hello = "EHLO me.example\n"
	const mails = "AUTH PLAIN AGFubgBzZWNyZXQ=\n\"\\x00ann\\x00secret\"\n" +
		"MAIL FROM:<ann@example.com>\nRCPT TO:<bob@example.com>\nRCPT TO:<nobody@example.com>\nRSET\n" +
		"MAIL FROM:<ann@example.com>\nRCPT TO:<bob@example.com>\nDATA\n\"Subject: x\\n\\n.dot\\n..\\nlast\\n\"\nQUIT\n"
	const done = "login ok\nfirst the server says 550 \"no such\\nmailbox\"\nsecond ok\nquit ok\n"
	for _, c := range []struct{ kind, early, told, out string }{
		{"p", "", hello + "STARTTLS\n" + hello + mails, "tls ok\n" + done},
		{"s", "", hello + mails, done},
		{"p", "250 injected", hello + "STARTTLS\n", ""},
	} {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		defer l.Close()
		at := l
		if c.kind == "s" {
			at = tls.NewListener(l, config)
		}
		told := make(chan string, 1)
		go func() { told <- mailbox(t, at, config, c.early) }()
		_, port, _ := net.SplitHostPort(l.Addr().String())
		file := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(file, []byte(c.kind+port), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := output(t, exe, file)
		if got := <-told; got != c.told {
			t.Errorf("%s: the server was told\n%s\nand not\n%s", c.kind, got, c.told)
		}
		if err != nil || c.out != "" && out != c.out || c.out == "" && strings.Contains(out, " ok\n") {
			t.Errorf("%s: %v, %q", c.kind, err, out)
		}
	}
}
