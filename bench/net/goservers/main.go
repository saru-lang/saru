// Command goservers has the servers in Go that bench/net compares with: a plain
// echo over TCP, and net/http.
package main

import (
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"time"
)

func main() {
	address := "127.0.0.1:" + os.Args[2]
	if os.Args[1] == "echo" {
		l, err := net.Listen("tcp", address)
		if err != nil {
			log.Fatal(err)
		}
		for {
			c, err := l.Accept()
			if err != nil {
				log.Fatal(err)
			}
			go talk(c)
		}
	}
	s := http.Server{
		Addr: address, ReadHeaderTimeout: 10 * time.Second, IdleTimeout: 60 * time.Second, WriteTimeout: 30 * time.Second,
		Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Content-Type", "text/plain; charset=utf-8")
			io.WriteString(w, "hello "+r.URL.Path[1:])
		}),
	}
	log.Fatal(s.ListenAndServe())
}

func talk(c net.Conn) {
	defer c.Close()
	data := make([]byte, 4096)
	for {
		n, err := c.Read(data)
		if err != nil {
			return
		}
		if _, err := c.Write(data[:n]); err != nil {
			return
		}
	}
}
