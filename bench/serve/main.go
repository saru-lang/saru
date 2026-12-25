// Command serve compares the shop as a server with C++ and Rust servers that
// do the same work: go run ./bench/serve
//
// All of them have one thread, wait with kqueue, and write and sync their log
// once for all requests that came in together. What counts is the processor
// time that the server takes for a request, because that is what a faster
// client cannot hide.
package main

import (
	"bytes"
	"flag"
	"fmt"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/toolchain"
)

const headers = "Host: 127.0.0.1:8080\r\n" +
	"User-Agent: Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36\r\n" +
	"Accept: text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8\r\n" +
	"Accept-Encoding: gzip, deflate, br, zstd\r\nAccept-Language: en-US,en;q=0.9\r\n" +
	"Cookie: session=4f1b0c2a9d7e4e6f8a1b2c3d4e5f6071; theme=dark\r\nCache-Control: max-age=0\r\n"

const look = "GET /customer/1 HTTP/1.1\r\n" + headers + "\r\n"
const order = "POST / HTTP/1.1\r\n" + headers + "Content-Length: 11\r\n\r\norder,1,7,1"

// mark ends the head of each answer.
const mark = "\r\n\r\n"

type load struct {
	name           string
	request        string
	clients, depth int
}

var loads = []load{
	{"look, one at a time", look, 64, 1},
	{"look, 32 at a time", look, 16, 32},
	{"order, one at a time", order, 256, 1},
	{"order, 32 at a time", order, 64, 32},
}

type result struct {
	rate   float64 // requests a second
	cpu    time.Duration
	memory int64
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "serve:", err)
		os.Exit(1)
	}
}

func command(name string, args ...string) {
	if out, err := exec.Command(name, args...).CombinedOutput(); err != nil {
		must(fmt.Errorf("%s: %w\n%s", name, err, out))
	}
}

// ask sends requests until stop and counts the answers.
func ask(address string, l load, stop *atomic.Bool, count *atomic.Int64) {
	c, err := net.Dial("tcp", address)
	must(err)
	defer c.Close()
	block := []byte(strings.Repeat(l.request, l.depth))
	in := make([]byte, 1<<16)
	kept := 0 // the end of what was read before, for a mark that is cut in two
	for !stop.Load() {
		_, err := c.Write(block)
		must(err)
		for seen := 0; seen < l.depth; {
			n, err := c.Read(in[kept:])
			must(err)
			n += kept
			seen += bytes.Count(in[:n], []byte(mark))
			kept = copy(in, in[max(0, n-len(mark)+1):n])
		}
		count.Add(int64(l.depth))
	}
}

func measure(exe, log string, l load, long time.Duration) result {
	os.Remove(log)
	defer os.Remove(log)
	free, err := net.Listen("tcp", "127.0.0.1:0")
	must(err)
	address := free.Addr().String()
	free.Close()
	_, port, _ := net.SplitHostPort(address)
	s := exec.Command(exe, port, log)
	must(s.Start())
	var c net.Conn
	for {
		if c, err = net.Dial("tcp", address); err == nil {
			break
		}
		time.Sleep(5 * time.Millisecond)
	}
	for _, body := range []string{"customer,1,1000000", "product,7,0,1000000"} {
		fmt.Fprintf(c, "POST / HTTP/1.1\r\nContent-Length: %d\r\n\r\n%s", len(body), body)
		_, err := c.Read(make([]byte, 4096))
		must(err)
	}
	c.Close()
	var stop atomic.Bool
	var count atomic.Int64
	var all sync.WaitGroup
	start := time.Now()
	for range l.clients {
		all.Add(1)
		go func() {
			defer all.Done()
			ask(address, l, &stop, &count)
		}()
	}
	time.Sleep(long)
	stop.Store(true)
	all.Wait()
	took := time.Since(start)
	s.Process.Kill()
	s.Wait()
	n := count.Load()
	return result{
		rate:   float64(n) / took.Seconds(),
		cpu:    (s.ProcessState.UserTime() + s.ProcessState.SystemTime()) / time.Duration(n),
		memory: s.ProcessState.SysUsage().(*syscall.Rusage).Maxrss,
	}
}

func main() {
	times := flag.Int("n", 3, "how often each load runs; the least processor time counts")
	long := flag.Duration("t", 1500*time.Millisecond, "how long each load runs")
	flag.Parse()
	dir, err := os.MkdirTemp("", "saru-serve")
	must(err)
	defer os.RemoveAll(dir)
	exe := func(kind string) string { return filepath.Join(dir, kind) }
	r, err := toolchain.Build("examples/shop", frontend.EntryName, exe("saru"), native.Options{Target: toolchain.Host()})
	must(err)
	if !r.OK {
		must(fmt.Errorf("%v", r.Diagnostics[0]))
	}
	command("clang++", "-std=c++20", "-O3", "-mcpu=native", "-o", exe("cpp"), "bench/serve/cpp/main.cpp")
	command("rustc", "--edition=2021", "-Copt-level=3", "-Ctarget-cpu=native", "-Cpanic=abort", "-Ccodegen-units=1", "-o", exe("rust"), "bench/serve/rust/main.rs")
	kinds := []string{"saru", "cpp", "rust"}
	fmt.Println("| requests | Saru | C++ | Rust | speed against the faster | Saru | C++ | Rust |")
	fmt.Println("|---|---|---|---|---|---|---|---|")
	for _, l := range loads {
		best := make([]result, len(kinds))
		for i := range *times {
			for k, kind := range kinds {
				r := measure(exe(kind), exe("log"), l, *long)
				if i == 0 {
					best[k] = r
				}
				best[k] = result{max(best[k].rate, r.rate), min(best[k].cpu, r.cpu), min(best[k].memory, r.memory)}
			}
		}
		us := func(k int) float64 { return float64(best[k].cpu.Nanoseconds()) / 1000 }
		mb := func(k int) float64 { return float64(best[k].memory) / (1 << 20) }
		fmt.Printf("| %s | %.2f µs | %.2f µs | %.2f µs | %.2fx | %.0f MB | %.0f MB | %.0f MB |\n", l.name, us(0), us(1), us(2), min(us(1), us(2))/us(0), mb(0), mb(1), mb(2))
	}
}
