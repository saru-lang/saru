package main

import (
	"bufio"
	"encoding/json"
	"os"

	"github.com/saru-lang/saru/pkg/toolchain"
)

func main() {
	in := bufio.NewReaderSize(os.Stdin, 1<<20)
	out := json.NewEncoder(os.Stdout)
	dec := json.NewDecoder(in)
	for {
		var t toolchain.Trial
		if dec.Decode(&t) != nil {
			return
		}
		o := toolchain.Ablate(t)
		if os.Getenv("ABLATE_TIMES") == "" {
			o.Lines = nil
		}
		out.Encode(o)
	}
}
