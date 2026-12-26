// Command net compares servers with a coroutine for each connection with those of
// Go: go run ./bench/net
//
// The clients run in this process and keep every connection busy with one
// request after another. What counts besides the rate is the processor time
// that the server takes for a request, because the clients take most of the
// rest of the machine.
package main

import (
	"bytes"
	"flag"
	"fmt"
	"io"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/toolchain"
)

type kind struct {
	name, request, end string
	size               int // of an answer, or 0 if only its end is known
}

var kinds = []kind{
	{name: "echo", request: strings.Repeat("0123456789abcdef", 4), size: 64},
	{name: "http", request: "GET /world HTTP/1.1\r\nHost: 127.0.0.1:8080\r\nUser-Agent: Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7)\r\nAccept: */*\r\nAccept-Encoding: gzip, deflate, br\r\nAccept-Language: en-US,en;q=0.9\r\n\r\n", end: "\r\n\r\nhello world"},
}

type result struct {
	rate          float64       // requests a second
	cpu           time.Duration // for a request
	idle, busiest int64         // bytes of memory with all connections open, and at most
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "net:", err)
		os.Exit(1)
	}
}

// ask sends one request and reads its answer.
func ask(c net.Conn, k kind, in []byte) error {
	if _, err := io.WriteString(c, k.request); err != nil {
		return err
	}
	for n := 0; ; {
		more, err := c.Read(in[n:])
		if err != nil {
			return err
		}
		n += more
		if k.size > 0 && n >= k.size || k.size == 0 && bytes.HasSuffix(in[:n], []byte(k.end)) {
			return nil
		}
	}
}

func resident(pid int) int64 {
	out, err := exec.Command("ps", "-o", "rss=", "-p", strconv.Itoa(pid)).Output()
	must(err)
	n, err := strconv.ParseInt(strings.TrimSpace(string(out)), 10, 64)
	must(err)
	return n * 1024
}

func dial(address string) (c net.Conn) {
	var err error
	for range 1000 {
		if c, err = net.Dial("tcp", address); err == nil {
			return c
		}
		time.Sleep(5 * time.Millisecond)
	}
	must(err)
	return nil
}

func spent(pid int) time.Duration {
	out, err := exec.Command("ps", "-o", "time=", "-p", strconv.Itoa(pid)).Output()
	must(err)
	m, s, _ := strings.Cut(strings.TrimSpace(string(out)), ":")
	minutes, _ := strconv.ParseFloat(m, 64)
	seconds, _ := strconv.ParseFloat(s, 64)
	return time.Duration((minutes*60 + seconds) * float64(time.Second))
}

func measure(k kind, clients int, long time.Duration, name string, args ...string) result {
	free, err := net.Listen("tcp", "127.0.0.1:0")
	must(err)
	address := free.Addr().String()
	free.Close()
	_, port, _ := net.SplitHostPort(address)
	s := exec.Command(name, append(args, port)...)
	s.Stderr = os.Stderr
	must(s.Start())
	dial(address).Close()
	conns := make([]net.Conn, clients)
	var next atomic.Int64
	var all sync.WaitGroup
	for range min(clients, 32) {
		all.Go(func() {
			in := make([]byte, 4096)
			for {
				i := int(next.Add(1)) - 1
				if i >= clients {
					return
				}
				conns[i] = dial(address)
				must(ask(conns[i], k, in))
			}
		})
	}
	all.Wait()
	idle := resident(s.Process.Pid)
	before := spent(s.Process.Pid)
	var stop atomic.Bool
	var count atomic.Int64
	start := time.Now()
	for _, c := range conns {
		all.Go(func() {
			in := make([]byte, 1024)
			n := 0
			for ; !stop.Load(); n++ {
				must(ask(c, k, in))
			}
			count.Add(int64(n))
		})
	}
	time.Sleep(long)
	stop.Store(true)
	all.Wait()
	took := time.Since(start)
	used := spent(s.Process.Pid) - before
	for _, c := range conns {
		c.(*net.TCPConn).SetLinger(0) // or its port would not be free for the next load
		c.Close()
	}
	s.Process.Kill()
	s.Wait()
	n := count.Load()
	busiest := s.ProcessState.SysUsage().(*syscall.Rusage).Maxrss
	return result{float64(n) / took.Seconds(), used / time.Duration(n), idle, busiest}
}

func main() {
	times := flag.Int("n", 3, "how often each load runs; the best counts")
	long := flag.Duration("t", 2*time.Second, "how long each load runs")
	only := flag.String("only", "", "the only server to measure: echo or http")
	conns := flag.Int("c", 0, "the only number of connections to measure")
	flag.Parse()
	dir, err := os.MkdirTemp("", "saru-net")
	must(err)
	defer os.RemoveAll(dir)
	golang := filepath.Join(dir, "go")
	if out, err := exec.Command("go", "build", "-o", golang, "./bench/net/go").CombinedOutput(); err != nil {
		must(fmt.Errorf("%w\n%s", err, out))
	}
	fmt.Println("| server | connections | Saru | Go | Saru, processor | Go, processor | Saru, idle and most memory | Go, idle and most memory |")
	fmt.Println("|---|---|---|---|---|---|---|---|")
	for _, k := range kinds {
		if *only != "" && *only != k.name {
			continue
		}
		exe := filepath.Join(dir, k.name)
		r, err := toolchain.Build("bench/net/saru", k.name, exe, native.Options{Target: toolchain.Host()})
		must(err)
		if !r.OK {
			must(fmt.Errorf("%v", r.Diagnostics[0]))
		}
		loads := []int{1, 100, 10000}
		if *conns > 0 {
			loads = []int{*conns}
		}
		for _, clients := range loads {
			var best [2]result
			for i := range *times {
				for w, r := range []result{measure(k, clients, *long, exe), measure(k, clients, *long, golang, k.name)} {
					if i == 0 {
						best[w] = r
					}
					best[w] = result{max(best[w].rate, r.rate), min(best[w].cpu, r.cpu), min(best[w].idle, r.idle), min(best[w].busiest, r.busiest)}
				}
			}
			mb := func(n int64) float64 { return float64(n) / (1 << 20) }
			us := func(r result) float64 { return float64(r.cpu.Nanoseconds()) / 1000 }
			s, g := best[0], best[1]
			fmt.Printf("| %s | %d | %.0f/s | %.0f/s | %.1f µs | %.1f µs | %.1f and %.1f MB | %.1f and %.1f MB |\n",
				k.name, clients, s.rate, g.rate, us(s), us(g), mb(s.idle), mb(s.busiest), mb(g.idle), mb(g.busiest))
		}
	}
}
