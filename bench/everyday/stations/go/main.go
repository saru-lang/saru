// Command go writes the least, the mean and the largest measurement of each station.
package main

import (
	"bufio"
	"bytes"
	"fmt"
	"log"
	"maps"
	"os"
	"slices"
	"strconv"
	"strings"
)

type station struct {
	least, most, sum float64
	count            int
}

func main() {
	file, err := os.Open(os.Args[1])
	if err != nil {
		log.Fatal(err)
	}
	defer file.Close()
	stations := map[string]*station{}
	lines := bufio.NewScanner(file)
	for lines.Scan() {
		name, number, ok := bytes.Cut(lines.Bytes(), []byte(";"))
		if !ok {
			log.Fatal("a line without ;")
		}
		degrees, err := strconv.ParseFloat(string(number), 64)
		if err != nil {
			log.Fatal(err)
		}
		s := stations[string(name)]
		if s == nil {
			stations[string(name)] = &station{degrees, degrees, degrees, 1}
			continue
		}
		s.least = min(s.least, degrees)
		s.most = max(s.most, degrees)
		s.sum += degrees
		s.count++
	}
	if err := lines.Err(); err != nil {
		log.Fatal(err)
	}
	var out []string
	for _, name := range slices.Sorted(maps.Keys(stations)) {
		s := stations[name]
		out = append(out, fmt.Sprintf("%s=%.1f/%.1f/%.1f", name, s.least, s.sum/float64(s.count), s.most))
	}
	fmt.Printf("{%s}\n", strings.Join(out, ", "))
}
