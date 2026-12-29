package main

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"time"

	"github.com/saru-lang/saru/bench/measure"
)

const serverName = "server"

// service is what the servers are asked, and the body that they have to send.
var service = measure.Service{Name: serverName,
	Request: "GET /users/42 HTTP/1.1\r\nHost: 127.0.0.1:8080\r\nUser-Agent: curl/8.7.1\r\nAccept: */*\r\n\r\n",
	End:     "\r\n\r\n" + `{"id":42,"name":"User 42","email":"user42@example.com","tags":["a","b","c"]}`}

const long = 2 * time.Second

// servers compares the servers. They may use all processors, and what counts is how much of
// their time a request takes, because the clients take most of the machine.
func (b *bench) servers() error {
	fmt.Println("\n| Connections | Server | Processor time of a request | Requests | Memory |")
	fmt.Println("| --- | --- | --- | --- | --- |")
	exes := map[int]string{}
	for _, l := range []int{saru, golang, rust} {
		exe, err := b.build(serverName, l)
		if errors.Is(err, exec.ErrNotFound) {
			fmt.Fprintf(os.Stderr, "server: without %s: %v\n", languages[l], err)
			continue
		}
		if err != nil {
			return err
		}
		exes[l] = exe
	}
	for _, clients := range []int{1, 100} {
		best := map[int]measure.Served{}
		for range 5 {
			for l, exe := range exes {
				r := measure.Server(service, clients, long, exe)
				if was, ok := best[l]; !ok || r.CPU < was.CPU {
					best[l] = r
				}
			}
		}
		for _, l := range []int{saru, golang, rust} {
			if s, ok := best[l]; ok {
				fmt.Printf("| %d | %s | %.1f µs | %.0f/s | %.1f MB |\n", clients, languages[l], float64(s.CPU.Nanoseconds())/1000, s.Rate, float64(s.Busiest)/(1<<20))
			}
		}
	}
	return nil
}
