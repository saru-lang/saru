// Command go writes the lines of files that match a regular expression, or only counts them.
package main

import (
	"bufio"
	"bytes"
	"fmt"
	"log"
	"os"
	"regexp"
)

func main() {
	count, pattern := os.Args[1] == "count", regexp.MustCompile(os.Args[2])
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	for _, path := range os.Args[3:] {
		text, err := os.ReadFile(path)
		if err != nil {
			log.Fatal(err)
		}
		found := 0
		for line := range bytes.Lines(text) {
			if !pattern.Match(bytes.TrimSuffix(line, []byte("\n"))) {
				continue
			}
			found++
			if !count {
				out.Write(line)
			}
		}
		if count {
			fmt.Fprintln(out, found)
		}
	}
}
