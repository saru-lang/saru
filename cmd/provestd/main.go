// Command provestd proves the standard library. It is a step of building saru,
// which carries the library inside and does not prove it again for those who
// use it. With no arguments it proves every module, and otherwise those named.
//
//	go run ./cmd/provestd [-less] [std::MODULE ...]
//
// The functions in over.txt may take more steps than the limits of a check. With -less,
// entries that are not needed go, and numbers that are too high get smaller. Otherwise
// these fail.
package main

import (
	"flag"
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
	less := flag.Bool("less", false, "take out of over.txt what is not needed")
	flag.Parse()
	modules := flag.Args()
	over, err := readList(overText)
	if err != nil {
		fmt.Println("FAIL:", err)
		os.Exit(1)
	}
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
				r, err := toolchain.CheckWith(m, toolchain.Options{Allowed: over.of(m)})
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
					for _, line := range over.compare(m, r.Over, r.Recalled, *less) {
						fmt.Printf("FAIL %s, so provestd -less has to change %s\n", line, overFile)
						failed = true
					}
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
	if err := over.write(); err != nil {
		fmt.Println("FAIL:", err)
		failed = true
	}
	if failed {
		os.Exit(1)
	}
}
