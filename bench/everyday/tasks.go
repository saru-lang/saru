package main

import (
	"archive/zip"
	"bufio"
	"bytes"
	"compress/zlib"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

// The languages of the second table, in its order.
const (
	saru = iota
	golang
	rust
	cpp
)

var languages = []string{"Saru", "Go", "Rust", "C++"}

// A tool is a rival of the first table.
type tool struct {
	name string
	args []string // the first one is its command
}

// A task is a line of one of the two tables: that against tools, or that against the same
// program in other languages.
type task struct {
	name  string
	does  string   // what the table says of it
	dir   string   // of the program
	args  []string // of the program in each language
	files []string // that it writes, besides its output
	needs []string // the inputs, by their names in inputs
	tools []tool
	// rivals are the languages of the second table.
	rivals []int
	// same says how the output of another version differs from that of Saru, if a task leaves
	// something open. Without it they have to be equal.
	same func(ours, other []byte) error
	// sized says that the outputs differ in size, and that the table tells it.
	sized bool
}

const (
	word       = "ERROR"
	expression = "svc-(0[0-9]|1[0-5]).*ms=[89][0-9]{2}"
	quality    = 85 // of a JPEG file, as in the programs
	width      = 3072
	height     = 2048
	smaller    = 16 // times, for a test
)

func times(n int, path string) []string {
	var paths []string
	for range n {
		paths = append(paths, path)
	}
	return paths
}

// with gives a command with the same file again and again, so that a run is long enough to
// be measured.
func with(n int, path string, command ...string) []string {
	return append(command, times(n, path)...)
}

func rg(n int, path string, args ...string) tool {
	return tool{"ripgrep", with(n, path, append([]string{"rg", "--no-config", "-uuu", "-j1"}, args...)...)}
}

func jq(n int, path, flag, filter string) []tool {
	return []tool{{"jq", with(n, path, "jq", flag, filter)}, {"jaq", with(n, path, "jaq", flag, filter)}}
}

func awk(n int, path, separator, program string) []tool {
	return []tool{
		{"mawk", with(n, path, "mawk", "-F", separator, program)},
		{"awk", with(n, path, "/usr/bin/awk", "-F", separator, program)}}
}

func wc(n int, path, flag string) []tool {
	return []tool{{"GNU wc", with(n, path, "gwc", flag)}, {"wc", with(n, path, "/usr/bin/wc", flag)}}
}

func sorting(n int, path string, flags ...string) []tool {
	return []tool{
		{"GNU sort", with(n, path, append([]string{"gsort", "--parallel=1"}, flags...)...)},
		{"sort", with(n, path, append([]string{"/usr/bin/sort"}, flags...)...)}}
}

var all = []int{golang, rust, cpp}

var tasks = []task{
	{name: "word", does: "lines with a word, in 50 MB, 4 times", dir: "search", needs: []string{"log.txt"},
		args: with(4, "log.txt", "count", word), tools: []tool{rg(4, "log.txt", "-c", word)}},
	{name: "expression", does: "lines that match `" + strings.ReplaceAll(expression, "|", `\|`) + "`, in 5 MB, a tenth of the log", dir: "search", needs: []string{"part.txt"},
		args: with(1, "part.txt", "lines", expression), tools: []tool{rg(1, "part.txt", expression)}},
	{name: "files", does: "lines with a word, in each of 10,000 files", dir: "search", needs: []string{"tree"},
		args: with(1, "tree", "count", "NEEDLE_A"), tools: []tool{rg(1, "tree", "-c", "NEEDLE_A")}, same: sameLines},
	{name: "levels", does: "`.level` of 100,000 records, twice", dir: "events", needs: []string{"events.ndjson"},
		args: with(2, "events.ndjson", "levels"), tools: jq(2, "events.ndjson", "-r", ".level")},
	{name: "failures", does: "`select(.status >= 400) \\| {id, level, ms}` of them, twice", dir: "events", needs: []string{"events.ndjson"},
		args: with(2, "events.ndjson", "failures"), tools: jq(2, "events.ndjson", "-c", "select(.status >= 400) | {id, level, ms}")},
	{name: "broken", does: "`.[] \\| select(.status >= 500) \\| .id` of one array of 15 MB, twice", dir: "events", needs: []string{"events.json"},
		args: with(2, "events.json", "broken"), tools: jq(2, "events.json", "-r", ".[] | select(.status >= 500) | .id")},
	{name: "tabs", does: "the sum of a column of 500,000 rows of TSV, 4 times", dir: "columns", needs: []string{"rows.tsv"},
		args: with(4, "rows.tsv", "tsv", "2"), tools: awk(4, "rows.tsv", `\t`, `{s+=$3} END{printf "%.0f\n", s}`)},
	{name: "commas", does: "the same of CSV, twice", dir: "columns", needs: []string{"rows.csv"},
		args: with(2, "rows.csv", "csv", "2"), tools: awk(2, "rows.csv", ",", `FNR>1{s+=$3} END{printf "%.0f\n", s}`)},
	{name: "lines", does: "`wc -l` of 50 MB, 10 times", dir: "count", needs: []string{"log.txt"},
		args: with(10, "log.txt", "lines"), tools: wc(10, "log.txt", "-l"), same: sameWords},
	{name: "words", does: "`wc -w` of 500,000 rows, 10 times", dir: "count", needs: []string{"rows.tsv"},
		args: with(10, "rows.tsv", "words"), tools: wc(10, "rows.tsv", "-w"), same: sameWords},
	{name: "sort", does: "500,000 lines, 50 MB, sorted", dir: "sort", needs: []string{"log.txt"},
		args: with(1, "log.txt", "lines"), tools: sorting(1, "log.txt")},
	{name: "numbers", does: "2,000,000 numbers, sorted", dir: "sort", needs: []string{"numbers.txt"},
		args: with(4, "numbers.txt", "numbers"), tools: sorting(4, "numbers.txt", "-n")},
	{name: "digest", does: "SHA-256 of 50 MB, 4 times", dir: "digest", needs: []string{"log.txt"},
		args: with(4, "log.txt"), tools: []tool{{"GNU sha256sum", with(4, "log.txt", "gsha256sum")}, {"sha256sum", with(4, "log.txt", "/sbin/sha256sum")}}},

	{name: "twitter", does: "twitter.json into types and back, 60 times", dir: "json", needs: []string{"twitter.json"},
		args: []string{"twitter", "twitter.json", "60"}, rivals: all, same: sameJSON},
	{name: "canada", does: "canada.json, all floats, 10 times", dir: "json", needs: []string{"canada.json"},
		args: []string{"canada", "canada.json", "10"}, rivals: all, same: sameJSON},
	{name: "catalog", does: "citm_catalog.json, 40 times", dir: "json", needs: []string{"citm_catalog.json"},
		args: []string{"catalog", "citm_catalog.json", "40"}, rivals: all, same: sameJSON},
	{name: "regions", does: "1,000,000 rows of CSV, added up by region", dir: "regions", needs: []string{"regions.csv"},
		args: []string{"regions.csv"}, rivals: all},
	{name: "stations", does: "10,000,000 of the billion rows", dir: "stations", needs: []string{"stations.txt"},
		args: []string{"stations.txt"}, rivals: all},
	{name: "search", does: "the task `expression` of above, also in 5 MB", dir: "search", needs: []string{"part.txt"},
		args: []string{"lines", expression, "part.txt"}, rivals: all},
	{name: "deflate", does: "two files of Silesia, 16 MB, into zlib streams, at the level that comes nearest in size: 4 in Go, 3 in Rust and C++", dir: "compress", needs: []string{"dickens", "xml"},
		args: []string{"deflate", "dickens", "xml"}, rivals: all, same: sameInside, sized: true},
	{name: "inflate", does: "zlib streams of four, 47 MB", dir: "compress", needs: []string{"dickens", "xml", "samba", "osdb"},
		args: []string{"inflate", "dickens.z", "xml.z", "samba.z", "osdb.z"}, rivals: all},
	{name: "read-png", does: "a picture of 6 megapixels from PNG", dir: "picture", needs: []string{"photo"},
		args: []string{"read-png", "photo.png"}, rivals: all},
	{name: "write-png", does: "and into PNG, with the setting that comes nearest in size: the default in Go and Rust, level 4 in C++", dir: "picture", needs: []string{"photo"},
		args: []string{"write-png", "photo.rgba", strconv.Itoa(width), strconv.Itoa(height)}, rivals: all, same: samePicture, sized: true},
	{name: "quick-png", does: "the same with the setting that takes the least time, which in Rust is the default", dir: "picture", needs: []string{"photo"},
		args: []string{"quick-png", "photo.rgba", strconv.Itoa(width), strconv.Itoa(height)}, rivals: all, same: samePicture, sized: true},
	{name: "read-jpeg", does: "the picture from JPEG", dir: "picture", needs: []string{"photo"},
		args: []string{"read-jpeg", "photo.jpg"}, rivals: all, same: nearPixels},
	{name: "write-jpeg", does: "and into JPEG, quality 85; Rust cannot halve the resolution of the colors as the others do", dir: "picture", needs: []string{"photo"},
		args: []string{"write-jpeg", "photo.rgba", strconv.Itoa(width), strconv.Itoa(height)}, rivals: all, same: nearPicture, sized: true},
	{name: "etl", does: "200 pages of JSON and 200,000 rows of CSV, joined, into CSV and JSON", dir: "etl", needs: []string{"accounts"},
		args: []string{"accounts", "."}, files: []string{"accounts.csv", "accounts.json"}, rivals: all},
}

// inputs makes each input in a directory. A small one is for a test: it takes no time, and
// asks no other computer for anything.
var inputs = map[string]func(dir string, isSmall bool) error{
	"log.txt":      text("log.txt", 500_000, writeLog),
	"part.txt":     text("part.txt", 50_000, writeLog),
	"rows.tsv":     text("rows.tsv", 500_000, func(w *bufio.Writer, n int) error { return writeRows(w, n, "", "\t") }),
	"rows.csv":     text("rows.csv", 500_000, writeTable),
	"regions.csv":  text("regions.csv", 1_000_000, writeTable),
	"numbers.txt":  text("numbers.txt", 500_000, writeNumbers),
	"stations.txt": text("stations.txt", 10_000_000, writeStations),
	"events.ndjson": text("events.ndjson", 100_000, func(w *bufio.Writer, n int) error {
		return writeEvents(w, n, "", "\n", "\n")
	}),
	"events.json": text("events.json", 100_000, func(w *bufio.Writer, n int) error { return writeEvents(w, n, "[", ",", "]\n") }),
	"tree": func(dir string, isSmall bool) error {
		return writeTree(filepath.Join(dir, "tree"), choose(isSmall, 3, 100))
	},
	"accounts": func(dir string, isSmall bool) error {
		return writeAccounts(filepath.Join(dir, "accounts"), choose(isSmall, 3, 200))
	},
	"photo": func(dir string, isSmall bool) error {
		return writePictures(dir, width/choose(isSmall, smaller, 1), height/choose(isSmall, smaller, 1))
	},
	"twitter.json":      sample("twitter.json"),
	"canada.json":       sample("canada.json"),
	"citm_catalog.json": sample("citm_catalog.json"),
	"dickens":           silesia("dickens"),
	"xml":               silesia("xml"),
	"samba":             silesia("samba"),
	"osdb":              silesia("osdb"),
}

func writeTable(w *bufio.Writer, rows int) error {
	return writeRows(w, rows, "id,region,bytes,ms,status\n", ",")
}

func choose(isSmall bool, small, large int) int {
	if isSmall {
		return small
	}
	return large
}

// text writes a file with the given number of lines, or a hundredth of them.
func text(name string, lines int, write func(*bufio.Writer, int) error) func(string, bool) error {
	return func(dir string, isSmall bool) error {
		file, err := os.Create(filepath.Join(dir, name))
		if err != nil {
			return err
		}
		defer file.Close()
		w := bufio.NewWriter(file)
		return errors.Join(write(w, lines/choose(isSmall, 100, 1)), w.Flush())
	}
}

// sample is a published file, or for a test one of the same form from testdata.
func sample(name string) func(string, bool) error {
	return func(dir string, isSmall bool) error {
		get := load
		if isSmall {
			get = func(name string) ([]byte, error) { return os.ReadFile(filepath.Join(home, "testdata", name)) }
		}
		data, err := get(name)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dir, name), data, 0o644)
	}
}

// silesia takes a file out of the corpus and writes it as it is and as a zlib stream, or for a
// test some lines of a log.
func silesia(name string) func(string, bool) error {
	return func(dir string, isSmall bool) error {
		var data []byte
		if isSmall {
			var log bytes.Buffer
			w := bufio.NewWriter(&log)
			if err := errors.Join(writeLog(w, 500*len(name)), w.Flush()); err != nil {
				return err
			}
			data = log.Bytes()
		} else {
			archive, err := load("silesia.zip")
			if err != nil {
				return err
			}
			files, err := zip.NewReader(bytes.NewReader(archive), int64(len(archive)))
			if err != nil {
				return err
			}
			file, err := files.Open(name)
			if err != nil {
				return err
			}
			defer file.Close()
			if data, err = io.ReadAll(file); err != nil {
				return err
			}
		}
		var packed bytes.Buffer
		w := zlib.NewWriter(&packed)
		w.Write(data)
		return errors.Join(w.Close(),
			os.WriteFile(filepath.Join(dir, name), data, 0o644),
			os.WriteFile(filepath.Join(dir, name+".z"), packed.Bytes(), 0o644))
	}
}

// chosen gives the tasks with the given names, or all.
func chosen(names []string) ([]task, error) {
	if len(names) == 0 {
		return tasks, nil
	}
	var some []task
	for _, name := range names {
		found := false
		for _, t := range tasks {
			if t.name == name {
				some, found = append(some, t), true
			}
		}
		if !found && name != serverName {
			return nil, fmt.Errorf("there is no task %s", name)
		}
	}
	return some, nil
}
