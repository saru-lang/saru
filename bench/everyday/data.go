package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/csv"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"image"
	"image/jpeg"
	"image/png"
	"io"
	"math"
	"math/rand"
	"net/http"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"time"
)

// The log, the events, the rows, the tree and the numbers are those of the command line suite
// of Blood, byte for byte: https://github.com/anomalyco/blood, apps/bdev/bench/cli/corpus.blood.
// Copyright (c) 2026 Anomaly, under the MIT license (THIRD_PARTY_LICENSES).

// chance is the source of the numbers in them.
type chance struct{ a, b int }

func (c *chance) next() int {
	c.a = (c.a*251 + 11) % 32749
	c.b = (c.b*241 + 7) % 32719
	return c.a*32719 + c.b
}

func writeLog(w *bufio.Writer, lines int) error {
	words := []string{"alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta", "iota", "kappa", "lambda", "mu"}
	levels := map[int]string{0: "ERROR", 1: "WARN", 2: "DEBUG"}
	c := chance{7, 11}
	for i := range lines {
		r := c.next()
		level := levels[r%20]
		if level == "" {
			level = "INFO"
		}
		fmt.Fprintf(w, "2026-12-10T12:%02d:%02dZ level=%s svc=svc-%02d host=node-%03d req=%07d ms=%03d trace=%08x msg=%s",
			i/60%60, i%60, level, r%32, r%128, i%10000000, r%900+1, r, words[r%12])
		if i%997 == 0 {
			w.WriteString(" NEEDLE_A")
		}
		w.WriteByte('\n')
	}
	return nil
}

func writeEvents(w *bufio.Writer, records int, before, between, after string) error {
	levels := []string{"info", "warn", "error", "debug"}
	c := chance{23, 17}
	w.WriteString(before)
	for i := 1; i <= records; i++ {
		r := c.next()
		status := 200
		if r%10 == 0 {
			status = 500
		} else if r%5 == 0 {
			status = 404
		}
		if i > 1 {
			w.WriteString(between)
		}
		fmt.Fprintf(w, `{"id":%d,"level":"%s","status":%d,"ms":%d,"user":"u%05d","path":"/api/v1/items/%d","shard":%d,"ok":%t,"message":"request %d completed"}`,
			i, levels[r%4], status, r%900+1, r%99999, r%5000, r%64, status == 200, i)
	}
	w.WriteString(after)
	return nil
}

func writeRows(w *bufio.Writer, rows int, header, separator string) error {
	regions := []string{"us-east", "us-west", "eu-west", "eu-central", "ap-south"}
	c := chance{41, 29}
	w.WriteString(header)
	for i := 1; i <= rows; i++ {
		r := c.next()
		status := 200
		if r%10 == 0 {
			status = 500
		}
		fmt.Fprintf(w, "%d%s%s%s%d%s%d%s%d\n", i, separator, regions[r%5], separator, r%100000, separator, r%2000, separator, status)
	}
	return nil
}

func writeNumbers(w *bufio.Writer, count int) error {
	c := chance{53, 31}
	for range count {
		fmt.Fprintf(w, "%d\n", c.next()%100001-50000)
	}
	return nil
}

func writeTree(dir string, directories int) error {
	kinds := []string{"log", "log", "log", "log", "txt", "txt", "txt", "blood", "blood", "json"}
	for d := range directories {
		in := filepath.Join(dir, fmt.Sprintf("d%02d", d))
		if err := os.MkdirAll(in, 0o755); err != nil {
			return err
		}
		for f := range 100 {
			i := d*100 + f
			text := fmt.Sprintf("alpha beta gamma delta %d\n", i)
			if i%37 == 0 {
				text = fmt.Sprintf("alpha beta gamma\nNEEDLE_A file %d\n", i)
			}
			if err := os.WriteFile(filepath.Join(in, fmt.Sprintf("file_%03d.%s", f, kinds[i%10])), []byte(text), 0o644); err != nil {
				return err
			}
		}
	}
	return nil
}

// What follows has the same shape as in Blood's other suites, and other values.

// writeStations writes measurements as the challenge of the billion rows has them.
func writeStations(w *bufio.Writer, rows int) error {
	r := rand.New(rand.NewSource(1))
	type station struct {
		name string
		mean float64
	}
	stations := make([]station, 413)
	for i := range stations {
		name := make([]byte, 3+r.Intn(14))
		for k := range name {
			name[k] = byte('a' + r.Intn(26))
		}
		name[0] -= 'a' - 'A'
		stations[i] = station{string(name), r.Float64()*45 - 10}
	}
	stations[0].name, stations[1].name = "Zürich", "Las Palmas de Gran Canaria"
	for range rows {
		s := stations[r.Intn(len(stations))]
		w.WriteString(s.name)
		w.WriteByte(';')
		tenths := int(math.Round(min(max(s.mean+r.NormFloat64()*10, -99.9), 99.9) * 10))
		if tenths < 0 {
			w.WriteByte('-')
			tenths = -tenths
		}
		w.WriteString(strconv.Itoa(tenths / 10))
		w.WriteByte('.')
		w.WriteByte(byte('0' + tenths%10))
		w.WriteByte('\n')
	}
	return nil
}

type user struct {
	ID      int    `json:"id"`
	Email   string `json:"email"`
	Plan    string `json:"plan"`
	Created string `json:"created_at"`
}

type page struct {
	Data []user  `json:"data"`
	Next *string `json:"next_cursor"`
}

const usersOfPage = 1000

// writeAccounts makes what the ETL program reads: the pages of an interface that lists users,
// and a table with some of the same users, both with doubles, blanks and capital letters.
func writeAccounts(dir string, pages int) error {
	if err := os.MkdirAll(filepath.Join(dir, "pages"), 0o755); err != nil {
		return err
	}
	r := rand.New(rand.NewSource(2))
	plans := []string{"free", "Pro", "team ", "ENTERPRISE"}
	segments := []string{"smb", "Mid-Market", "enterprise, eu", "self \"serve\"", " startup"}
	began := time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC)
	people := pages * usersOfPage
	email := func(i int) string {
		s := fmt.Sprintf("user%d@example-%d.com", i, i%977)
		if i%7 == 0 {
			s = strings.ToUpper(s[:1]) + s[1:] + " "
		}
		return s
	}
	for n := 1; n <= pages; n++ {
		var p page
		for range usersOfPage {
			i := r.Intn(people)
			p.Data = append(p.Data, user{i, email(i), plans[r.Intn(len(plans))], began.Add(time.Duration(i) * time.Minute).Format(time.RFC3339)})
		}
		if n < pages {
			next := strconv.Itoa(n + 1)
			p.Next = &next
		}
		text, err := json.Marshal(p)
		if err != nil {
			return err
		}
		if err := os.WriteFile(filepath.Join(dir, "pages", strconv.Itoa(n)+".json"), text, 0o644); err != nil {
			return err
		}
	}
	var table bytes.Buffer
	w := csv.NewWriter(&table)
	w.Write([]string{"email", "spend_cents", "last_seen", "segment"})
	zones := []*time.Location{time.UTC, time.FixedZone("", 2*3600), time.FixedZone("", -(9*3600 + 1800))}
	for range people {
		i := r.Intn(people)
		seen := began.Add(time.Duration(r.Intn(300*86400)) * time.Second).In(zones[r.Intn(3)])
		w.Write([]string{email(i), strconv.Itoa(r.Intn(10000000)), seen.Format(time.RFC3339), segments[r.Intn(len(segments))]})
	}
	w.Flush()
	return os.WriteFile(filepath.Join(dir, "accounts.csv"), table.Bytes(), 0o644)
}

// writePictures makes a picture like a photograph, with soft shapes, edges and noise, in the
// three forms that the programs read.
func writePictures(dir string, width, height int) error {
	r := rand.New(rand.NewSource(3))
	type spot struct{ x, y, size, r, g, b float64 }
	spots := make([]spot, 24)
	for i := range spots {
		spots[i] = spot{r.Float64(), r.Float64(), 0.05 + r.Float64()*0.2, r.Float64()*160 - 80, r.Float64()*160 - 80, r.Float64()*160 - 80}
	}
	part := func(v float64) byte { return byte(min(max(v+r.NormFloat64()*3, 0), 255)) }
	p := image.NewNRGBA(image.Rect(0, 0, width, height))
	for y := range height {
		for x := range width {
			u, v := float64(x)/float64(width), float64(y)/float64(height)
			red, green, blue := 90+60*v, 110+40*u, 150-70*v
			for i, s := range spots {
				d := ((u-s.x)*(u-s.x) + (v-s.y)*(v-s.y)) / (s.size * s.size)
				if i%3 == 0 && d > 1 || d > 6 {
					continue
				}
				near := math.Exp(-d)
				red, green, blue = red+near*s.r, green+near*s.g, blue+near*s.b
			}
			copy(p.Pix[p.PixOffset(x, y):], []byte{part(red), part(green), part(blue), 255})
		}
	}
	var asPng, asJpeg bytes.Buffer
	if err := errors.Join(png.Encode(&asPng, p), jpeg.Encode(&asJpeg, p, &jpeg.Options{Quality: 85})); err != nil {
		return err
	}
	return errors.Join(
		os.WriteFile(filepath.Join(dir, "photo.rgba"), p.Pix, 0o644),
		os.WriteFile(filepath.Join(dir, "photo.png"), asPng.Bytes(), 0o644),
		os.WriteFile(filepath.Join(dir, "photo.jpg"), asJpeg.Bytes(), 0o644))
}

// What others have published is loaded once and kept in the cache of the user.
var published = map[string]struct{ from, sum string }{
	"twitter.json":      {examples + "twitter.json", "30721e496a8d73cfc50658923c34eb2c0fbe15ee6835005e43ee624d8dedf200"},
	"canada.json":       {examples + "canada.json", "f83b3b354030d5dd58740c68ac4fecef64cb730a0d12a90362a7f23077f50d78"},
	"citm_catalog.json": {examples + "citm_catalog.json", "a73e7a883f6ea8de113dff59702975e60119b4b58d451d518a929f31c92e2059"},
	"silesia.zip":       {"https://sun.aei.polsl.pl/~sdeor/corpus/silesia.zip", "0626e25f45c0ffb5dc801f13b7c82a3b75743ba07e3a71835a41e3d9f63c77af"},
}

const examples = "https://raw.githubusercontent.com/simdjson/simdjson-data/4197c425e857f0ec38e89822fdd0bd9ea21f4daf/jsonexamples/"

func load(name string) ([]byte, error) {
	cache, err := os.UserCacheDir()
	if err != nil {
		return nil, err
	}
	dir := filepath.Join(cache, "saru-bench")
	path := filepath.Join(dir, name)
	p := published[name]
	if data, err := os.ReadFile(path); err == nil && isSum(data, p.sum) {
		return data, nil
	}
	r, err := http.Get(p.from)
	if err != nil {
		return nil, err
	}
	defer r.Body.Close()
	data, err := io.ReadAll(r.Body)
	if err != nil {
		return nil, err
	}
	if !isSum(data, p.sum) {
		return nil, fmt.Errorf("%s: %s, and not the file that this benchmark knows", p.from, r.Status)
	}
	return data, errors.Join(os.MkdirAll(dir, 0o755), os.WriteFile(path, data, 0o644))
}

func isSum(data []byte, sum string) bool {
	is := sha256.Sum256(data)
	return hex.EncodeToString(is[:]) == sum
}
