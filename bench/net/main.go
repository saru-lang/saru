// Command net compares servers with a coroutine for each connection with those of
// Go: go run ./bench/net
//
// The clients run in this process and keep every connection busy with one
// request after another. What counts besides the rate is the processor time
// that the server takes for a request, because the clients take most of the
// rest of the machine.
package main

import (
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/saru-lang/saru/bench/measure"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/toolchain"
)

var kinds = []measure.Service{
	{Name: "echo", Request: strings.Repeat("0123456789abcdef", 4), Size: 64},
	{Name: "http", Request: "GET /world HTTP/1.1\r\nHost: 127.0.0.1:8080\r\nUser-Agent: Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7)\r\nAccept: */*\r\nAccept-Encoding: gzip, deflate, br\r\nAccept-Language: en-US,en;q=0.9\r\n\r\n", End: "\r\n\r\nhello world"},
}

func main() {
	times := flag.Int("n", 3, "how often each load runs; the best counts")
	long := flag.Duration("t", 2*time.Second, "how long each load runs")
	only := flag.String("only", "", "the only server to measure: echo or http")
	conns := flag.Int("c", 0, "the only number of connections to measure")
	flag.Parse()
	dir, err := os.MkdirTemp("", "saru-net")
	measure.Must(err)
	defer os.RemoveAll(dir)
	golang := filepath.Join(dir, "go")
	if out, err := exec.Command("go", "build", "-o", golang, "./bench/net/go").CombinedOutput(); err != nil {
		measure.Must(fmt.Errorf("%w\n%s", err, out))
	}
	fmt.Println("| server | connections | Saru | Go | Saru, processor | Go, processor | Saru, idle and most memory | Go, idle and most memory |")
	fmt.Println("|---|---|---|---|---|---|---|---|")
	for _, k := range kinds {
		if *only != "" && *only != k.Name {
			continue
		}
		exe := filepath.Join(dir, k.Name)
		r, err := toolchain.Build("bench/net/saru", k.Name, exe, native.Options{Target: toolchain.Host()})
		measure.Must(err)
		if !r.OK {
			measure.Must(fmt.Errorf("%v", r.Diagnostics[0]))
		}
		loads := []int{1, 100, 10000}
		if *conns > 0 {
			loads = []int{*conns}
		}
		for _, clients := range loads {
			var best [2]measure.Served
			for i := range *times {
				for w, r := range []measure.Served{measure.Server(k, clients, *long, exe), measure.Server(k, clients, *long, golang, k.Name)} {
					if i == 0 {
						best[w] = r
					}
					best[w] = measure.Served{Rate: max(best[w].Rate, r.Rate), CPU: min(best[w].CPU, r.CPU), Idle: min(best[w].Idle, r.Idle), Busiest: min(best[w].Busiest, r.Busiest)}
				}
			}
			mb := func(n int64) float64 { return float64(n) / (1 << 20) }
			us := func(r measure.Served) float64 { return float64(r.CPU.Nanoseconds()) / 1000 }
			s, g := best[0], best[1]
			fmt.Printf("| %s | %d | %.0f/s | %.0f/s | %.1f µs | %.1f µs | %.1f and %.1f MB | %.1f and %.1f MB |\n",
				k.Name, clients, s.Rate, g.Rate, us(s), us(g), mb(s.Idle), mb(s.Busiest), mb(g.Idle), mb(g.Busiest))
		}
	}
}
