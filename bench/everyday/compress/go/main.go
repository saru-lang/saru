// Command go compresses files as zlib streams, or reads such files.
package main

import (
	"bytes"
	"compress/zlib"
	"io"
	"log"
	"os"
)

func main() {
	for _, path := range os.Args[2:] {
		data, err := os.ReadFile(path)
		if err != nil {
			log.Fatal(err)
		}
		if os.Args[1] == "deflate" {
			err = deflate(data)
		} else {
			err = inflate(data)
		}
		if err != nil {
			log.Fatal(err)
		}
	}
}

func deflate(data []byte) error {
	// The level whose output is nearest in size to that of the others.
	to, err := zlib.NewWriterLevel(os.Stdout, 4)
	if err != nil {
		return err
	}
	if _, err := to.Write(data); err != nil {
		return err
	}
	return to.Close()
}

func inflate(data []byte) error {
	from, err := zlib.NewReader(bytes.NewReader(data))
	if err != nil {
		return err
	}
	_, err = io.Copy(os.Stdout, from)
	return err
}
