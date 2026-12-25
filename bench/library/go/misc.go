package main

import (
	"archive/tar"
	"bufio"
	"bytes"
	"context"
	"encoding/json/v2"
	"fmt"
	htmlpkg "html"
	htmltemplate "html/template"
	"io"
	"io/fs"
	"log/slog"
	"mime"
	"mime/multipart"
	"net/mail"
	"net/netip"
	"net/textproto"
	"net/url"
	"path"
	"regexp"
	"strings"
	"testing/fstest"
	"text/scanner"
	"text/tabwriter"
	texttemplate "text/template"
	"time"
	"uuid"

	"index/suffixarray"
)

func regexpBench(which, times int, sec [][]byte) result {
	text := string(sec[sText])
	switch which {
	case 106:
		re := regexp.MustCompile(`needle`)
		us, h := benchLoop(times, func(k int) int {
			if re.MatchString(text) {
				return 1
			}
			return 0
		})
		return result{us: us, checksum: h}
	case 107:
		re := regexp.MustCompile(`(abc)([fgh])`)
		us, h := benchLoop(times, func(k int) int {
			found := re.FindAllStringSubmatchIndex(text, -1)
			hh := mix(0, len(found))
			for _, m := range found {
				for _, v := range m {
					if v < 0 {
						hh = mix(hh, 0)
					} else {
						hh = mix(hh, v+1)
					}
				}
			}
			return hh
		})
		return result{us: us, checksum: h}
	case 108:
		re := regexp.MustCompile(`(a+)+c`)
		bt := string(sec[sBacktrack])
		us, h := benchLoop(times, func(k int) int {
			if re.MatchString(bt) {
				return 1
			}
			return 0
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func templateBench(which, times int, sec [][]byte) result {
	var data any
	must(json.Unmarshal(sec[sTmplData], &data))
	switch which {
	case 109:
		t, err := texttemplate.New("page").Parse(string(sec[sTmplText]))
		must(err)
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			if err := t.Execute(&buf, data); err != nil {
				return -1
			}
			return mixBytes(0, buf.Bytes())
		})
		return result{us: us, checksum: h}
	case 110:
		t, err := htmltemplate.New("page").Parse(string(sec[sTmplHTML]))
		must(err)
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			if err := t.Execute(&buf, data); err != nil {
				return -1
			}
			return mixBytes(0, buf.Bytes())
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func miscBench(which, times int, sec [][]byte) result {
	text := sec[sText]
	switch which {
	case 111:
		s := string(text)
		us, h := benchLoop(times, func(k int) int {
			return mixBytes(0, []byte(htmlpkg.EscapeString(s)))
		})
		return result{us: us, checksum: h}
	case 112:
		s := string(text)
		us, h := benchLoop(times, func(k int) int {
			var sc scanner.Scanner
			sc.Init(strings.NewReader(s))
			sc.Mode = scanner.ScanIdents | scanner.ScanInts | scanner.ScanFloats | scanner.ScanChars | scanner.ScanStrings | scanner.ScanRawStrings
			hh := 0
			for {
				tok := sc.Scan()
				if tok == scanner.EOF {
					break
				}
				code := 8
				switch tok {
				case scanner.Ident:
					code = 1
				case scanner.Int:
					code = 2
				case scanner.Float:
					code = 3
				case scanner.Char:
					code = 4
				case scanner.String:
					code = 5
				case scanner.RawString:
					code = 6
				case scanner.Comment:
					code = 7
				}
				hh = mix(hh, code)
				hh = mixBytes(hh, []byte(sc.TokenText()))
			}
			return hh
		})
		return result{us: us, checksum: h}
	case 113:
		words := wordsOf(sec[sWords])
		rows := make([][]string, 100)
		var sb strings.Builder
		for i := range rows {
			rows[i] = []string{words[i*4], words[i*4+1], words[i*4+2], words[i*4+3]}
			sb.WriteString(strings.Join(rows[i], "\t"))
			sb.WriteByte('\n')
		}
		tableText := sb.String()
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			w := tabwriter.NewWriter(&buf, 0, 0, 1, ' ', 0)
			_, _ = w.Write([]byte(tableText))
			_ = w.Flush()
			return mixBytes(0, buf.Bytes())
		})
		return result{us: us, checksum: h}
	case 114:
		words := wordsOf(sec[sWords])
		form := strings.Repeat("%s-", 7) + "%s"
		args := make([]any, 8)
		for i := range args {
			args[i] = words[i]
		}
		us, h := benchLoop(times, func(k int) int {
			return mixBytes(0, []byte(fmt.Sprintf(form, args...)))
		})
		return result{us: us, checksum: h}
	case 115:
		t := time.Date(2026, 12, 23, 19, 4, 5, 250000000, time.UTC)
		layout := "2006-01-02T15:04:05.000Z07:00"
		us, h := benchLoop(times, func(k int) int {
			return mixBytes(0, []byte(t.Format(layout)))
		})
		return result{us: us, checksum: h}
	case 116:
		layout := "2006-01-02T15:04:05.000Z07:00"
		s := "2026-12-23T19:04:05.250Z"
		us, h := benchLoop(times, func(k int) int {
			t, err := time.Parse(layout, s)
			if err != nil {
				return -1
			}
			hh := mix(0, t.Year())
			hh = mix(hh, int(t.Month()))
			hh = mix(hh, t.Day())
			hh = mix(hh, t.Hour())
			hh = mix(hh, t.Minute())
			hh = mix(hh, t.Second())
			hh = mix(hh, t.Nanosecond()/1000000)
			return hh
		})
		return result{us: us, checksum: h}
	case 117:
		lines := linesOf(sec[sURLs])
		us, h := benchLoop(times, func(k int) int {
			u, err := url.Parse(lines[k%len(lines)])
			if err != nil {
				return -1
			}
			port := 0
			if p := u.Port(); p != "" {
				fmt.Sscanf(p, "%d", &port)
			}
			hh := mixBytes(0, []byte(u.Scheme))
			user := ""
			if u.User != nil {
				user = u.User.Username()
			}
			hh = mixBytes(hh, []byte(user))
			hh = mixBytes(hh, []byte(u.Hostname()))
			hh = mix(hh, port)
			hh = mixBytes(hh, []byte(u.Path))
			hh = mixBytes(hh, []byte(u.RawQuery))
			hh = mixBytes(hh, []byte(u.Fragment))
			return hh
		})
		return result{us: us, checksum: h}
	case 118:
		lines := linesOf(sec[sMails])
		us, h := benchLoop(times, func(k int) int {
			a, err := mail.ParseAddress(lines[k%len(lines)])
			if err != nil {
				return -1
			}
			hh := mixBytes(0, []byte(a.Name))
			hh = mixBytes(hh, []byte(a.Address))
			return hh
		})
		return result{us: us, checksum: h}
	case 119:
		hdr := sec[sHeaders]
		us, h := benchLoop(times, func(k int) int {
			r := textproto.NewReader(bufio.NewReader(bytes.NewReader(hdr)))
			m, err := r.ReadMIMEHeader()
			if err != nil {
				return -1
			}
			sum, count := 0, 0
			for name, vals := range m {
				for _, v := range vals {
					c := mixBytes(0, []byte(name))
					c = mixBytes(c, []byte(v))
					sum = (sum + c) % mod
					count++
				}
			}
			return mix(mix(0, count), sum)
		})
		return result{us: us, checksum: h}
	case 120:
		lines := linesOf(sec[sIPs])
		us, h := benchLoop(times, func(k int) int {
			a, err := netip.ParseAddr(lines[k%len(lines)])
			if err != nil {
				return -1
			}
			return mixBytes(0, a.AsSlice())
		})
		return result{us: us, checksum: h}
	case 121:
		enc := sec[sMime]
		us, h := benchLoop(times, func(k int) int {
			var d mime.WordDecoder
			out, err := d.DecodeHeader(string(enc))
			if err != nil {
				return -1
			}
			return mixBytes(0, []byte(out))
		})
		return result{us: us, checksum: h}
	case 122:
		body, boundary := sec[sMultipart], string(sec[sBoundary])
		us, h := benchLoop(times, func(k int) int {
			r := multipart.NewReader(bytes.NewReader(body), boundary)
			hh := 0
			count := 0
			for {
				p, err := r.NextPart()
				if err == io.EOF {
					break
				}
				if err != nil {
					return -1
				}
				data, err := io.ReadAll(p)
				if err != nil {
					return -1
				}
				count++
				hh = mixBytes(hh, data)
				sum, hc := 0, 0
				for name, vals := range p.Header {
					for _, v := range vals {
						c := mixBytes(0, []byte(name))
						c = mixBytes(c, []byte(v))
						sum = (sum + c) % mod
						hc++
					}
				}
				hh = mix(mix(hh, hc), sum)
			}
			return mix(hh, count)
		})
		return result{us: us, checksum: h}
	case 123:
		us, h := benchLoop(times, func(k int) int {
			sc := bufio.NewScanner(bytes.NewReader(text))
			count, total, first := 0, 0, 0
			for sc.Scan() {
				line := sc.Bytes()
				count++
				total = (total + len(line)) % mod
				if len(line) > 0 {
					first = (first + int(line[0])) % mod
				}
			}
			if sc.Err() != nil {
				return -1
			}
			return mix(mix(mix(0, count), total), first)
		})
		return result{us: us, checksum: h}
	case 124:
		ar := sec[sTar]
		us, h := benchLoop(times, func(k int) int {
			m := fstest.MapFS{}
			tr := tar.NewReader(bytes.NewReader(ar))
			for {
				hd, err := tr.Next()
				if err == io.EOF {
					break
				}
				if err != nil {
					return -1
				}
				data, err := io.ReadAll(tr)
				if err != nil {
					return -1
				}
				m[hd.Name] = &fstest.MapFile{Data: data, Mode: 0o644}
			}
			sum, count := 0, 0
			err := fs.WalkDir(m, ".", func(p string, d fs.DirEntry, err error) error {
				if err != nil {
					return err
				}
				if p == "." {
					return nil
				}
				c := mixBytes(0, []byte(p))
				if d.IsDir() {
					c = mix(c, 1)
				} else {
					c = mix(c, 0)
				}
				sum = (sum + c) % mod
				count++
				return nil
			})
			if err != nil {
				return -1
			}
			return mix(mix(0, count), sum)
		})
		return result{us: us, checksum: h}
	case 125:
		saText := sec[sSAText]
		var last *suffixarray.Index
		us, h := benchLoop(times, func(k int) int {
			last = suffixarray.New(saText)
			return 0
		})
		h = mix(h, len(last.Lookup([]byte("ab"), -1)))
		return result{us: us, checksum: h}
	case 126:
		saText := sec[sSAText]
		idx := suffixarray.New(saText)
		us, h := benchLoop(times, func(k int) int {
			pos := idx.Lookup([]byte("ab"), 1000000)
			sum := 0
			for _, p := range pos {
				sum = (sum + p) % mod
			}
			return mix(mix(0, len(pos)), sum)
		})
		return result{us: us, checksum: h}
	case 127:
		lines := linesOf(sec[sPaths])
		us, h := benchLoop(times, func(k int) int {
			return mixBytes(0, []byte(path.Clean(lines[k%len(lines)])))
		})
		return result{us: us, checksum: h}
	case 128:
		lines := linesOf(sec[sPaths])
		names := make([]string, len(lines))
		for i, l := range lines {
			names[i] = path.Base(l)
		}
		us, h := benchLoop(times, func(k int) int {
			ok, err := path.Match("file*.txt", names[k%len(names)])
			if err != nil {
				return -1
			}
			if ok {
				return 1
			}
			return 0
		})
		return result{us: us, checksum: h}
	case 129:
		u, err := uuid.Parse(string(sec[sUUIDStr]))
		must(err)
		us, h := benchLoop(times, func(k int) int {
			return mixBytes(0, []byte(u.String()))
		})
		return result{us: us, checksum: h}
	case 130:
		s := string(sec[sUUIDStr])
		us, h := benchLoop(times, func(k int) int {
			u, err := uuid.Parse(s)
			if err != nil {
				return -1
			}
			return mixBytes(0, u[:])
		})
		return result{us: us, checksum: h}
	case 131:
		var buf bytes.Buffer
		handler := slog.NewTextHandler(&buf, nil)
		at := time.Date(2026, 12, 23, 19, 4, 5, 250000000, time.UTC)
		us, h := benchLoop(times, func(k int) int {
			buf.Reset()
			rec := slog.NewRecord(at, slog.LevelInfo, "hello", 0)
			rec.AddAttrs(slog.Int("id", 7), slog.String("name", "ann"))
			if err := handler.Handle(context.Background(), rec); err != nil {
				return -1
			}
			return mixBytes(0, buf.Bytes())
		})
		return result{us: us, checksum: h}
	}
	return result{}
}
