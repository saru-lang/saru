// Command provestd proves the standard library. It is a step of building saru,
// which carries the library inside and does not prove it again for those who
// use it. With no arguments it proves every module, and otherwise those named.
//
//	go run ./cmd/provestd [std::MODULE ...]
package main

import (
	"fmt"
	"os"
	"runtime"
	"sync"
	"time"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/toolchain"
	"github.com/saru-lang/saru/std"
)

func main() {
	modules := os.Args[1:]
	if len(modules) == 0 {
		modules = std.Modules()
	}
	todo := make(chan string)
	var mu sync.Mutex
	failed := false
	var wg sync.WaitGroup
	for range min(runtime.GOMAXPROCS(0), len(modules)) {
		wg.Go(func() {
			for m := range todo {
				start := time.Now()
				r, err := toolchain.Check(m)
				took := time.Since(start).Seconds()
				mu.Lock()
				switch {
				case err != nil:
					fmt.Printf("FAIL %s %.1fs: %v\n", m, took, err)
					failed = true
				case len(r.Diagnostics) > 0:
					for _, d := range r.Diagnostics {
						fmt.Println(d)
					}
					fmt.Printf("FAIL %s %.1fs\n", m, took)
					failed = true
				default:
					fmt.Printf("ok %s %.1fs, %d proved, %d reused\n", m, took, r.Proved, r.Reused)
				}
				mu.Unlock()
			}
		})
	}
	for _, m := range modules {
		todo <- m
	}
	close(todo)
	wg.Wait()
	// The modules were checked in one process, and share what was read of them.
	if err := frontend.KeptAsRead(); err != nil {
		fmt.Printf("FAIL: %v, so nothing here is proved\n", err)
		failed = true
	}
	if failed {
		os.Exit(1)
	}
}
