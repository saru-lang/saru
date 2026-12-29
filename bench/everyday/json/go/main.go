// Command go reads a file into values and writes them as JSON again, as often as it is told.
package main

import (
	"bytes"
	"encoding/json"
	"log"
	"os"
	"strconv"
)

func main() {
	text, err := os.ReadFile(os.Args[2])
	if err != nil {
		log.Fatal(err)
	}
	times, err := strconv.Atoi(os.Args[3])
	if err != nil {
		log.Fatal(err)
	}
	var out []byte
	for range times {
		switch os.Args[1] {
		case "twitter":
			out, err = readAndWrite[Search](text)
		case "canada":
			out, err = readAndWrite[Place](text)
		default:
			out, err = readAndWrite[Catalog](text)
		}
		if err != nil {
			log.Fatal(err)
		}
	}
	os.Stdout.Write(out)
}

func readAndWrite[T any](text []byte) ([]byte, error) {
	var value T
	if err := json.Unmarshal(text, &value); err != nil {
		return nil, err
	}
	var out bytes.Buffer
	to := json.NewEncoder(&out)
	to.SetEscapeHTML(false)
	err := to.Encode(value)
	return out.Bytes(), err
}
