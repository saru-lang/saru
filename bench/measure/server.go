package measure

import (
	"bytes"
	"fmt"
	"io"
	"net"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

// A Service is a server that is asked the same again and again.
type Service struct {
	Name, Request, End string
	Size               int // of an answer, or 0 if only its end is known
}

// Served is what a server was found to do.
type Served struct {
	Rate          float64       // requests a second
	CPU           time.Duration // for a request
	Idle, Busiest int64         // bytes of memory with all connections open, and at most
}

// Must ends the benchmark if something went wrong.
func Must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "bench:", err)
		os.Exit(1)
	}
}

// ask sends one request and reads its answer.
func ask(c net.Conn, k Service, in []byte) error {
	if _, err := io.WriteString(c, k.Request); err != nil {
		return err
	}
	for n := 0; ; {
		more, err := c.Read(in[n:])
		if err != nil {
			return err
		}
		n += more
		if k.Size > 0 && n >= k.Size || k.Size == 0 && bytes.HasSuffix(in[:n], []byte(k.End)) {
			return nil
		}
	}
}

func resident(pid int) int64 {
	out, err := exec.Command("ps", "-o", "rss=", "-p", strconv.Itoa(pid)).Output()
	Must(err)
	n, err := strconv.ParseInt(strings.TrimSpace(string(out)), 10, 64)
	Must(err)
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
	Must(err)
	return nil
}

func spent(pid int) time.Duration {
	out, err := exec.Command("ps", "-o", "time=", "-p", strconv.Itoa(pid)).Output()
	Must(err)
	m, s, _ := strings.Cut(strings.TrimSpace(string(out)), ":")
	minutes, _ := strconv.ParseFloat(m, 64)
	seconds, _ := strconv.ParseFloat(s, 64)
	return time.Duration((minutes*60 + seconds) * float64(time.Second))
}

// Server starts a server, whose last argument is the port, and keeps the given number of
// connections busy with one request after another. The clients run in this process and take
// most of the machine, so the processor time says more than the rate.
func Server(k Service, clients int, long time.Duration, name string, args ...string) Served {
	free, err := net.Listen("tcp", "127.0.0.1:0")
	Must(err)
	address := free.Addr().String()
	free.Close()
	_, port, _ := net.SplitHostPort(address)
	s := exec.Command(name, append(args, port)...)
	s.Stderr = os.Stderr
	Must(s.Start())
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
				Must(ask(conns[i], k, in))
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
				Must(ask(c, k, in))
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
	return Served{float64(n) / took.Seconds(), used / time.Duration(n), idle, busiest}
}
