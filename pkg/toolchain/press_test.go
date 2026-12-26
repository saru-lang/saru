package toolchain

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"
)

// asked gives a port where nobody answers, and never listens there itself.
func asked(t *testing.T) string {
	for {
		port := strconv.Itoa(20000 + int(ports.Add(1))%12000)
		c, err := net.Dial("tcp", "127.0.0.1:"+port)
		if err != nil {
			return port
		}
		c.Close()
	}
}

type pressing struct {
	address string
	cmd     *exec.Cmd
	said    *bytes.Buffer
	stop    func()
	began   time.Time
}

func begins(t *testing.T, exe, port string) *pressing {
	r := &pressing{address: "127.0.0.1:" + port, said: &bytes.Buffer{}}
	file := filepath.Join(os.TempDir(), "press"+port)
	os.WriteFile(file, []byte("plain\n"+r.address+"\nx"), 0o644)
	ctx, stop := context.WithCancel(context.Background())
	r.cmd = exec.CommandContext(ctx, exe, file)
	r.cmd.Stdout, r.cmd.Stderr = r.said, r.said
	r.began = time.Now()
	if err := r.cmd.Start(); err != nil {
		t.Error(err)
	}
	r.stop = func() { stop(); r.cmd.Wait(); os.Remove(file) }
	return r
}

func pressed(address string) error {
	tr := &http.Transport{DisableKeepAlives: true}
	defer tr.CloseIdleConnections()
	c := http.Client{Transport: tr, Timeout: 20 * time.Second}
	seen := time.AfterFunc(6*time.Second, func() { look(address) })
	defer seen.Stop()
	a, err := c.Get("http://" + address + "/a%20b?c=d&e")
	if err != nil {
		return err
	}
	defer a.Body.Close()
	b, err := io.ReadAll(a.Body)
	if err == nil && (a.StatusCode != 201 || !strings.HasPrefix(string(b), "GET /a%20b?c=d&e")) {
		err = fmt.Errorf("%d %.100q", a.StatusCode, b)
	}
	return err
}

var looks atomic.Int64

// look shows what a server is at that has not answered for long.
func look(address string) {
	if looks.Add(1) > 12 {
		return
	}
	port := address[strings.Index(address, ":")+1:]
	out, _ := exec.Command("bash", "-c", `echo "LOOK `+port+` at $(date +%T.%N) load $(cat /proc/loadavg)"; ss -tanoi "sport = :`+port+` or dport = :`+port+`" | grep -v TIME-WAIT | head -40
for p in $(pgrep -f press`+port+`); do echo "process $p"; for t in /proc/$p/task/*; do echo "$(basename $t) $(grep State $t/status) $(cat $t/wchan) | $(cat $t/syscall) | $(grep ctxt $t/status | tr '\n' ' ')"; done; ls -l /proc/$p/fd | tail -n +2 | awk '{print $9,$10,$11}' | head -30 | tr '\n' ';'; for f in /proc/$p/fdinfo/*; do grep -H tfd $f; done | head -30; grep -m3 -E 'r-xp|rw-p' /proc/$p/maps; done`).CombinedOutput()
	fmt.Printf("%s\n", out)
}

func span() time.Duration {
	n, _ := strconv.Atoi(os.Getenv("PRESS"))
	return time.Duration(n) * time.Second
}

func TestPressServer(t *testing.T) {
	exe := program(t, strings.Replace(gateways, `    if parts[0] == "fcgi":`, `    if parts[0] == "plain":
        _ = http.listenAndServe[Tells](parts[1], Tells("own"))
        return
    if parts[0] == "fcgi":`, 1), "fn f(s: bytes):\n    ensure true\n", "f")
	var wrong, starts, requests, others atomic.Int64
	fails := func(what string, r *pressing, err error) {
		if errors.Is(err, syscall.EADDRNOTAVAIL) { // the system has no number left for us
			time.Sleep(50 * time.Millisecond)
			return
		}
		if wrong.Add(1) < 20 {
			again := pressed(r.address)
			t.Errorf("%s: %v, alive %v, says %q, asked again: %v", what, err, r.cmd.Process.Signal(syscall.Signal(0)) == nil, r.said, again)
		}
	}
	// Servers that begin, and are asked at once.
	until := time.Now().Add(span())
	var lock sync.Mutex
	least := time.Hour
	var all sync.WaitGroup
	for range 6 {
		all.Add(1)
		go func() {
			defer all.Done()
			for time.Now().Before(until) {
				r := begins(t, exe, asked(t))
				for {
					if time.Since(r.began) > 10*time.Second {
						fails("no server", r, nil)
						break
					}
					if c, err := net.Dial("tcp", r.address); err == nil {
						took := time.Since(r.began)
						lock.Lock()
						least = min(least, took)
						lock.Unlock()
						c.Close()
						break
					}
				}
				if err := pressed(r.address); err != nil {
					fails("fresh", r, err)
				}
				starts.Add(1)
				r.stop()
			}
		}()
	}
	all.Wait()
	t.Logf("%d fresh servers, the first took a connection after %v", starts.Load(), least)
	// One server, whose connections close in all ways ahead of requests.
	r := begins(t, exe, asked(t))
	defer r.stop()
	for c, err := net.Dial("tcp", r.address); ; c, err = net.Dial("tcp", r.address) {
		if time.Since(r.began) > 10*time.Second {
			t.Fatal(err)
		}
		if err == nil {
			c.Close()
			break
		}
	}
	until = time.Now().Add(span())
	for w := range 16 {
		all.Add(1)
		go func() {
			defer all.Done()
			for i := w; time.Now().Before(until); i++ {
				for k := range 1 + i%4 {
					c, err := net.Dial("tcp", r.address)
					if err != nil {
						fails("connect", r, err)
						continue
					}
					switch (i/4 + k) % 5 {
					case 1:
						c.(*net.TCPConn).SetLinger(0)
					case 2:
						io.WriteString(c, "GET /x HTTP/1.1\r\nHo")
					case 3:
						io.WriteString(c, "GET /x HTTP/1.1\r\nHost: a\r\n\r\n")
						c.(*net.TCPConn).SetLinger(0)
					case 4:
						c.(*net.TCPConn).CloseWrite()
					}
					c.Close()
					others.Add(1)
				}
				if err := pressed(r.address); err != nil {
					fails("ahead", r, err)
				}
				requests.Add(1)
			}
		}()
	}
	all.Wait()
	t.Logf("%d requests behind %d connections that close, %d wrong", requests.Load(), others.Load(), wrong.Load())
}

// Whether somebody takes connections at a port that freePort has given, while
// others start programs. No server is there at all.
func TestPressPorts(t *testing.T) {
	self, _ := os.Executable()
	for name, port := range map[string]func(*testing.T) string{"now": freePort, "asked": asked} {
		until := time.Now().Add(span() / 2)
		var tried, taken, twice, reset atomic.Int64
		var some atomic.Value
		var all sync.WaitGroup
		for range 6 {
			all.Add(1)
			go func() {
				defer all.Done()
				for time.Now().Before(until) {
					exec.Command(self, "-test.run", "^$").Run()
				}
			}()
		}
		for range 4 {
			all.Add(1)
			go func() {
				defer all.Done()
				for time.Now().Before(until) {
					address := "127.0.0.1:" + port(t)
					tried.Add(1)
					// As gateway does: a program starts, and then somebody asks.
					cmd := exec.Command("/bin/true")
					cmd.Start()
					if c, err := net.Dial("tcp", address); err == nil {
						taken.Add(1)
						c.Close()
						if err := pressed(address); err != nil {
							some.Store(err.Error())
							if twice.Add(1); strings.Contains(err.Error(), "reset") {
								reset.Add(1)
							}
						}
					}
					cmd.Wait()
				}
			}()
		}
		all.Wait()
		t.Logf("%s: %d ports, a connection to nobody %d times, a request failed behind it %d times, %d of them by a reset: %v", name, tried.Load(), taken.Load(), twice.Load(), reset.Load(), some.Load())
	}
}
