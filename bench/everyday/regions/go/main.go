// Command go adds up the rows of a table for each region.
package main

import (
	"bufio"
	"encoding/csv"
	"fmt"
	"io"
	"log"
	"maps"
	"os"
	"slices"
	"strconv"
)

type total struct{ rows, size, ms int }

func main() {
	file, err := os.Open(os.Args[1])
	if err != nil {
		log.Fatal(err)
	}
	defer file.Close()
	table := csv.NewReader(bufio.NewReader(file))
	table.ReuseRecord = true
	if _, err := table.Read(); err != nil {
		log.Fatal(err)
	}
	totals := map[string]*total{}
	for {
		row, err := table.Read()
		if err == io.EOF {
			break
		}
		if err != nil {
			log.Fatal(err)
		}
		size, err := strconv.Atoi(row[2])
		if err != nil {
			log.Fatal(err)
		}
		ms, err := strconv.Atoi(row[3])
		if err != nil {
			log.Fatal(err)
		}
		t := totals[row[1]]
		if t == nil {
			t = &total{}
			totals[row[1]] = t
		}
		t.rows++
		t.size += size
		t.ms += ms
	}
	for _, region := range slices.Sorted(maps.Keys(totals)) {
		t := totals[region]
		fmt.Printf("%s,%d,%d,%d\n", region, t.rows, t.size, t.ms)
	}
}
