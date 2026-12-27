// Command library compares the standard library of Saru with that of Go,
// module by module. It builds both sides, generates one input file, finds a
// repeat count near 100 ms for every item, and prints the best of several runs.
package main

import (
	"archive/tar"
	"archive/zip"
	"bytes"
	"compress/flate"
	"compress/gzip"
	"compress/lzw"
	"crypto"
	"crypto/aes"
	"crypto/cipher"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/ed25519"
	"crypto/elliptic"
	"crypto/mldsa"
	"crypto/mlkem"
	"crypto/rsa"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/base64"
	"encoding/binary"
	"encoding/csv"
	"encoding/json"
	"encoding/pem"
	"errors"
	"flag"
	"fmt"
	"image"
	"image/color"
	"image/gif"
	"image/jpeg"
	"image/png"
	"io"
	"math"
	"math/big"
	"math/rand/v2"
	"mime/multipart"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"
	"time"
)

type bench struct {
	which  int
	module string
	what   string
	unit   string // "ns" or "MB/s"
	bytes  int64  // per iteration, for MB/s
	size   bool   // output size may differ; report it
}

var benches = []bench{
	{1, "slices", "sort int random 1M", "ns", 0, false},
	{2, "slices", "sort int sorted 1M", "ns", 0, false},
	{3, "slices", "sort f64 300k", "ns", 0, false},
	{4, "slices", "sort bytes 100k words", "ns", 0, false},
	{5, "slices", "search int 1M", "ns", 0, false},
	{6, "map", "insert int keys", "ns", 0, false},
	{7, "map", "lookup int keys", "ns", 0, false},
	{8, "map", "insert bytes keys", "ns", 0, false},
	{9, "map", "lookup bytes keys", "ns", 0, false},
	{10, "container/heap", "push and pop", "ns", 0, false},
	{12, "strings", "index at end, short pattern", "ns", 0, false},
	{13, "strings", "split", "ns", 0, false},
	{14, "strings", "replace", "ns", 0, false},
	{15, "strings", "toUpper", "ns", 0, false},
	{16, "strings", "fields and trim", "ns", 0, false},
	{17, "strings", "equalFold", "ns", 0, false},
	{18, "strconv", "parse int", "ns", 0, false},
	{19, "strconv", "format int", "ns", 0, false},
	{20, "strconv", "parse f64", "ns", 0, false},
	{21, "strconv", "format f64", "ns", 0, false},
	{22, "unicode/utf8", "isValid", "MB/s", 1000000, false},
	{23, "unicode/utf8", "count", "MB/s", 1000000, false},
	{24, "math", "sin", "ns", 0, false},
	{25, "math", "exp", "ns", 0, false},
	{26, "math", "log", "ns", 0, false},
	{27, "math", "pow", "ns", 0, false},
	{28, "math/big", "mul 1000 digits", "ns", 0, false},
	{29, "math/big", "mul 100000 digits", "ns", 0, false},
	{30, "math/big", "divide 2000 by 1000 digits", "ns", 0, false},
	{31, "math/big", "text 1000 digits", "ns", 0, false},
	{32, "math/big", "modExp 256-bit", "ns", 0, false},
	{33, "math/rand", "PCG", "ns", 0, false},
	{34, "math/rand", "ChaCha8", "ns", 0, false},
	{35, "math/bits", "ones count", "ns", 0, false},
	{36, "hash/crc32", "1 MB", "MB/s", 1000000, false},
	{37, "hash/crc64", "1 MB", "MB/s", 1000000, false},
	{38, "hash/adler32", "1 MB", "MB/s", 1000000, false},
	{39, "hash/fnv", "1 MB", "MB/s", 1000000, false},
	{40, "crypto/sha1", "64 B", "ns", 0, false},
	{41, "crypto/sha1", "1 MB", "MB/s", 1000000, false},
	{42, "crypto/sha256", "64 B", "ns", 0, false},
	{43, "crypto/sha256", "1 MB", "MB/s", 1000000, false},
	{44, "crypto/sha512", "64 B", "ns", 0, false},
	{45, "crypto/sha512", "1 MB", "MB/s", 1000000, false},
	{46, "crypto/sha3", "64 B", "ns", 0, false},
	{47, "crypto/sha3", "1 MB", "MB/s", 1000000, false},
	{48, "crypto/hmac", "SHA-256 1 MB", "MB/s", 1000000, false},
	{49, "crypto/cipher", "AES-GCM seal 64 B", "ns", 0, false},
	{50, "crypto/cipher", "AES-GCM open 64 B", "ns", 0, false},
	{51, "crypto/cipher", "AES-GCM seal 1 MB", "MB/s", 1000000, false},
	{52, "crypto/cipher", "AES-GCM open 1 MB", "MB/s", 1000000, false},
	{53, "crypto/cipher", "AES-CTR 1 MB", "MB/s", 1000000, false},
	{54, "crypto/cipher", "AES-CBC decrypt 1 MB", "MB/s", 1000000, false},
	{55, "crypto/ed25519", "sign", "ns", 0, true},
	{56, "crypto/ed25519", "verify", "ns", 0, false},
	{57, "crypto/ecdsa", "P-256 sign", "ns", 0, true},
	{58, "crypto/ecdsa", "P-256 verify", "ns", 0, false},
	{59, "crypto/ecdsa", "P-384 sign", "ns", 0, true},
	{60, "crypto/ecdsa", "P-384 verify", "ns", 0, false},
	{61, "crypto/ecdh", "X25519", "ns", 0, false},
	{62, "crypto/ecdh", "P-256", "ns", 0, false},
	{63, "crypto/rsa", "2048 sign PSS", "ns", 0, true},
	{64, "crypto/rsa", "2048 verify PSS", "ns", 0, false},
	{65, "crypto/mlkem", "ML-KEM-768 encapsulate", "ns", 0, true},
	{66, "crypto/mlkem", "ML-KEM-768 decapsulate", "ns", 0, false},
	{67, "crypto/mldsa", "ML-DSA-65 sign", "ns", 0, true},
	{68, "crypto/mldsa", "ML-DSA-65 verify", "ns", 0, false},
	{69, "crypto/pbkdf2", "SHA-256 1000 rounds", "ns", 0, false},
	{70, "encoding/json", "read", "MB/s", 1, false},
	{71, "encoding/json", "write", "ns", 0, false},
	{72, "encoding/json/jsontext", "read tokens", "MB/s", 1, false},
	{73, "encoding/xml", "read", "MB/s", 1, false},
	{74, "encoding/csv", "read", "MB/s", 1, false},
	{75, "encoding/csv", "write", "ns", 0, false},
	{76, "encoding/base64", "encode", "MB/s", 1000000, false},
	{77, "encoding/base64", "decode", "MB/s", 1333336, false},
	{78, "encoding/hex", "encode", "MB/s", 1000000, false},
	{79, "encoding/hex", "decode", "MB/s", 1000000, false},
	{80, "encoding/binary", "varint encode", "ns", 0, false},
	{81, "encoding/binary", "varint decode", "ns", 0, false},
	{82, "encoding/pem", "write", "ns", 0, false},
	{83, "encoding/pem", "read", "ns", 0, false},
	{84, "encoding/asn1", "items of certificate", "ns", 0, false},
	{85, "crypto/x509", "read certificate", "ns", 0, false},
	{86, "compress/flate", "compress Fast", "MB/s", 1000000, true},
	{87, "compress/flate", "compress Usual", "MB/s", 1000000, true},
	{88, "compress/flate", "compress Best", "MB/s", 1000000, true},
	{89, "compress/flate", "decompress", "MB/s", 1000000, false},
	{90, "compress/gzip", "compress", "MB/s", 1000000, true},
	{91, "compress/gzip", "decompress", "MB/s", 1000000, false},
	{92, "compress/bzip2", "decompress", "MB/s", 180000, false},
	{93, "compress/lzw", "compress", "MB/s", 1000000, true},
	{94, "compress/lzw", "decompress", "MB/s", 1000000, false},
	{95, "archive/tar", "read", "MB/s", 1, false},
	{96, "archive/tar", "write", "ns", 0, true},
	{97, "archive/zip", "read", "MB/s", 1, false},
	{98, "archive/zip", "write", "ns", 0, true},
	{99, "image/png", "read", "ns", 0, false},
	{100, "image/png", "write", "ns", 0, true},
	{101, "image/jpeg", "read", "ns", 0, false},
	{102, "image/jpeg", "write", "ns", 0, true},
	{103, "image/gif", "read", "ns", 0, false},
	{104, "image/gif", "write", "ns", 0, true},
	{105, "image/draw", "over", "ns", 0, false},
	{106, "regexp", "simple match", "MB/s", 1000000, false},
	{107, "regexp", "find all with groups", "MB/s", 1000000, false},
	{108, "regexp", "backtracking pattern", "MB/s", 100001, false},
	{109, "text/template", "render", "ns", 0, false},
	{110, "html/template", "render", "ns", 0, false},
	{111, "html", "escape", "MB/s", 1000000, false},
	{112, "text/scanner", "tokens", "MB/s", 1000000, false},
	{113, "text/tabwriter", "write", "ns", 0, false},
	{114, "fmt", "sprintf", "ns", 0, false},
	{115, "time", "format date", "ns", 0, false},
	{116, "time", "parse date", "ns", 0, false},
	{117, "net/url", "parse", "ns", 0, false},
	{118, "net/mail", "parse address", "ns", 0, false},
	{119, "net/textproto", "read headers", "ns", 0, false},
	{120, "net/netip", "parse", "ns", 0, false},
	{121, "mime", "decode words", "ns", 0, false},
	{122, "mime/multipart", "read", "MB/s", 1, false},
	{123, "bufio", "read lines", "MB/s", 1000000, false},
	{124, "io/fs", "walk tree", "ns", 0, false},
	{125, "index/suffixarray", "build", "ns", 0, false},
	{126, "index/suffixarray", "search", "ns", 0, false},
	{127, "path", "clean", "ns", 0, false},
	{128, "path", "match", "ns", 0, false},
	{129, "uuid", "format", "ns", 0, false},
	{130, "uuid", "parse", "ns", 0, false},
	{131, "log/slog", "write line", "ns", 0, false},
}

// Section numbers, in the same order as the Go and Saru benchmarks.
const (
	sIntRand = iota
	sIntSorted
	sFloats
	sWords
	sText
	sUTF8
	sIntTexts
	sFloatTexts
	sJSON
	sXML
	sCSV
	sVarint
	sCert
	sFlate
	sGzip
	sBzip2
	sLzw
	sTar
	sZip
	sPNG
	sJPEG
	sGIF
	sTmplText
	sTmplHTML
	sTmplData
	sURLs
	sMails
	sHeaders
	sIPs
	sMime
	sMultipart
	sBoundary
	sSAText
	sUUID
	sUUIDStr
	sPaths
	sKey32
	sNonce12
	sIV16
	sGCM64
	sGCM1M
	sCBC1M
	sEdSeed
	sEdPub
	sEdSig
	sEc256Secret
	sEc256Pub
	sEc256Digest
	sEc256R
	sEc256S
	sEc256Chance
	sEc384Secret
	sEc384Pub
	sEc384Digest
	sEc384R
	sEc384S
	sEc384Chance
	sEcdhXSecret
	sEcdhXPub
	sEcdhPSecret
	sEcdhPPub
	sRsaN
	sRsaE
	sRsaP
	sRsaQ
	sRsaDP
	sRsaDQ
	sRsaQInv
	sRsaDigest
	sRsaSalt
	sRsaSig
	sMlkemSeed
	sMlkemCT
	sMldsaSeed
	sMldsaPub
	sMldsaMsg
	sMldsaChance
	sMldsaSig
	sBig1000A
	sBig1000B
	sBig100000A
	sBig100000B
	sBigDivA
	sBigDivB
	sBigModA
	sBigModB
	sBigModM
	sChaChaSeed
	sRsaD
	sBacktrack
	sCount
)

var bzip2Base64 = "QlpoOTFBWSZTWYYx2WQAVe/TgAAQQAEEAD////AwAXgAKAAAAAFAAAAAApVCg0DTCabRtRmCVW8EqsAlVyBKrAJVfYJVaglVkCVWoJVcASq+ASq/gSq+gSq5glVkCVXMCVWwJVZglV1BKruCVXEEqtgSq9ASq6AlVkCVWYJVYBKrqCVWgJVbwSq1BKruCVWgJVcQSq7AlVsCVWgJVYBKrAJVfoKlTwCVXgEqvIu5IpwoSEMY7LIA"

type detReader struct {
	seed [32]byte
	ctr  uint64
	buf  []byte
}

func (r *detReader) Read(p []byte) (int, error) {
	n := 0
	for n < len(p) {
		if len(r.buf) == 0 {
			h := sha256.New()
			h.Write(r.seed[:])
			var b [8]byte
			binary.BigEndian.PutUint64(b[:], r.ctr)
			r.ctr++
			h.Write(b[:])
			r.buf = h.Sum(nil)
		}
		k := copy(p[n:], r.buf)
		r.buf = r.buf[k:]
		n += k
	}
	return n, nil
}

func newDet(seed string) *detReader {
	return &detReader{seed: sha256.Sum256([]byte(seed))}
}

func det(seed string, n int) []byte {
	out := make([]byte, n)
	if _, err := io.ReadFull(newDet(seed), out); err != nil {
		panic(err)
	}
	return out
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "library:", err)
		os.Exit(1)
	}
}

func u32(v uint32) []byte {
	b := make([]byte, 4)
	binary.BigEndian.PutUint32(b, v)
	return b
}

func u64(v uint64) []byte {
	b := make([]byte, 8)
	binary.BigEndian.PutUint64(b, v)
	return b
}

func padBig(x *big.Int, n int) []byte {
	b := x.Bytes()
	if len(b) >= n {
		return b[:n]
	}
	out := make([]byte, n)
	copy(out[n-len(b):], b)
	return out
}

func compressFlate(data []byte, level int) []byte {
	var buf bytes.Buffer
	w, err := flate.NewWriter(&buf, level)
	must(err)
	_, err = w.Write(data)
	must(err)
	must(w.Close())
	return buf.Bytes()
}

func compressGzip(data []byte) []byte {
	var buf bytes.Buffer
	w := gzip.NewWriter(&buf)
	_, err := w.Write(data)
	must(err)
	must(w.Close())
	return buf.Bytes()
}

func compressLZW(data []byte) []byte {
	var buf bytes.Buffer
	w := lzw.NewWriter(&buf, lzw.LSB, 8)
	_, err := w.Write(data)
	must(err)
	must(w.Close())
	return buf.Bytes()
}

func buildSections() [][]byte {
	r := rand.New(rand.NewPCG(0x5a17, 0x9e37))
	sec := make([][]byte, sCount)

	ints := make([]uint32, 1000000)
	var ib bytes.Buffer
	for i := range ints {
		ints[i] = uint32(r.IntN(1000000000))
		ib.Write(u32(ints[i]))
	}
	sec[sIntRand] = ib.Bytes()
	sorted := append([]uint32(nil), ints...)
	sort.Slice(sorted, func(i, j int) bool { return sorted[i] < sorted[j] })
	var sb bytes.Buffer
	for _, v := range sorted {
		sb.Write(u32(v))
	}
	sec[sIntSorted] = sb.Bytes()

	floats := make([]float64, 300000)
	var fb bytes.Buffer
	for i := range floats {
		floats[i] = 0.5 + r.Float64()*9.5
		fb.Write(u64(math.Float64bits(floats[i])))
	}
	sec[sFloats] = fb.Bytes()

	var wb bytes.Buffer
	for range 100000 {
		w := make([]byte, 8)
		for j := range w {
			w[j] = byte('a' + r.IntN(26))
		}
		wb.Write(w)
	}
	sec[sWords] = wb.Bytes()

	// Text is 1 MB of lines of words, of which a few come often, as in a language. The
	// letters n, e and d never come in it, so that only the end is "needle".
	letters := "aaaiiioooutttssrrhlcmfpgwybvk"
	words := make([]string, 4000)
	for i := range words {
		w := make([]byte, 2+r.IntN(4)+min(i/300, 5))
		for j := range w {
			w[j] = letters[r.IntN(len(letters))]
		}
		words[i] = string(w)
	}
	often := rand.NewZipf(r, 1.1, 4, uint64(len(words)-1))
	var text []byte
	for line := 0; len(text) < 1000000; {
		w := words[often.Uint64()]
		if line += len(w) + 1; line > 72 {
			text, line = append(text, '\n'), len(w)+1
		} else {
			text = append(text, ' ')
		}
		text = append(text, w...)
	}
	text = text[:1000000]
	copy(text[len(text)-6:], "needle")
	sec[sText] = text

	// Valid UTF-8 of mixed character widths, padded to exactly 1 MB.
	var ub bytes.Buffer
	runes := []rune{'a', 'é', '中', '😀', ' ', 'z'}
	for ub.Len() < 1000000 {
		for _, c := range runes {
			if ub.Len()+len(string(c)) > 1000000 {
				break
			}
			ub.WriteString(string(c))
		}
	}
	for ub.Len() < 1000000 {
		ub.WriteByte(' ')
	}
	sec[sUTF8] = ub.Bytes()

	var intTexts bytes.Buffer
	for range 4096 {
		v := r.Uint64() % 1000000000000000000
		fmt.Fprintf(&intTexts, "%018d\n", v)
	}
	sec[sIntTexts] = intTexts.Bytes()

	var floatTexts bytes.Buffer
	for range 4096 {
		v := 0.5 + r.Float64()*9.5
		fmt.Fprintf(&floatTexts, "%.9f\n", v)
	}
	sec[sFloatTexts] = floatTexts.Bytes()

	type jsonItem struct {
		ID     int      `json:"id"`
		Name   string   `json:"name"`
		Score  int      `json:"score"`
		Active bool     `json:"active"`
		Tags   []string `json:"tags"`
	}
	items := make([]jsonItem, 2000)
	for i := range items {
		items[i] = jsonItem{ID: i, Name: fmt.Sprintf("item%d", i%97), Score: (i * 37) % 1000, Active: i%3 == 0, Tags: []string{"a", "b"}}
	}
	js, err := json.Marshal(items)
	must(err)
	sec[sJSON] = js

	var xb strings.Builder
	xb.WriteString("<catalog>")
	for i := range 1000 {
		fmt.Fprintf(&xb, "<item id=\"%d\"><name>item%d</name><price>%d</price></item>", i, i%97, i%500)
	}
	xb.WriteString("</catalog>")
	sec[sXML] = []byte(xb.String())

	var cb bytes.Buffer
	cw := csv.NewWriter(&cb)
	for i := range 2000 {
		must(cw.Write([]string{fmt.Sprintf("%d", i), fmt.Sprintf("item,%d", i%97), `a "quote"`, fmt.Sprintf("%d", i*17%1000)}))
	}
	cw.Flush()
	must(cw.Error())
	sec[sCSV] = cb.Bytes()

	var vb bytes.Buffer
	var tmp [binary.MaxVarintLen64]byte
	for i := range 4096 {
		v := uint64(i*7919%1000000000) + 17
		n := binary.PutUvarint(tmp[:], v)
		vb.Write(tmp[:n])
	}
	sec[sVarint] = vb.Bytes()

	// A self-signed certificate.
	_, edPriv, err := ed25519.GenerateKey(newDet("cert-ed25519"))
	must(err)
	tmpl := &x509.Certificate{
		SerialNumber: big.NewInt(1),
		Subject:      pkix.Name{CommonName: "bench.example"},
		NotBefore:    time.Unix(1700000000, 0).UTC(),
		NotAfter:     time.Unix(2000000000, 0).UTC(),
		DNSNames:     []string{"bench.example"},
	}
	certDER, err := x509.CreateCertificate(newDet("cert-sign"), tmpl, tmpl, edPriv.Public(), edPriv)
	must(err)
	sec[sCert] = certDER

	sec[sFlate] = compressFlate(text, flate.DefaultCompression)
	sec[sGzip] = compressGzip(text)
	bz, err := base64.StdEncoding.DecodeString(bzip2Base64)
	must(err)
	sec[sBzip2] = bz
	sec[sLzw] = compressLZW(text)

	// tar and zip archives with the same small files.
	var tb bytes.Buffer
	tw := tar.NewWriter(&tb)
	var zb bytes.Buffer
	zw := zip.NewWriter(&zb)
	for i := range 16 {
		data := text[i*4096 : (i+1)*4096]
		name := fmt.Sprintf("file%02d.txt", i)
		must(tw.WriteHeader(&tar.Header{Name: name, Mode: 0o644, Size: int64(len(data)), ModTime: time.Unix(1700000000, 0).UTC(), Format: tar.FormatUSTAR}))
		_, err := tw.Write(data)
		must(err)
		zh := &zip.FileHeader{Name: name, Method: zip.Deflate}
		zh.Modified = time.Unix(1700000000, 0).UTC()
		w, err := zw.CreateHeader(zh)
		must(err)
		_, err = w.Write(data)
		must(err)
	}
	must(tw.Close())
	must(zw.Close())
	sec[sTar] = tb.Bytes()
	sec[sZip] = zb.Bytes()

	// One 128x128 picture, stored as PNG, JPEG and GIF.
	img := image.NewRGBA(image.Rect(0, 0, 128, 128))
	for y := range 128 {
		for x := range 128 {
			c := color.RGBA{uint8(x * 2), uint8(y * 2), uint8((x + y) % 256), 255}
			if (x-64)*(x-64)+(y-64)*(y-64) < 900 {
				c = color.RGBA{250, 60, 40, 255}
			}
			img.SetRGBA(x, y, c)
		}
	}
	var pb bytes.Buffer
	must(png.Encode(&pb, img))
	sec[sPNG] = pb.Bytes()
	var jb bytes.Buffer
	must(jpeg.Encode(&jb, img, &jpeg.Options{Quality: 80}))
	sec[sJPEG] = jb.Bytes()
	pal := color.Palette{color.Black, color.White, color.RGBA{250, 60, 40, 255}, color.RGBA{40, 80, 220, 255}, color.RGBA{60, 200, 90, 255}}
	pimg := image.NewPaletted(img.Rect, pal)
	for y := range 128 {
		for x := range 128 {
			c := img.RGBAAt(x, y)
			best := 0
			bestD := 1 << 30
			for k, p := range pal {
				pr, pg, pb2, _ := p.RGBA()
				d := abs(int(c.R)-int(pr>>8)) + abs(int(c.G)-int(pg>>8)) + abs(int(c.B)-int(pb2>>8))
				if d < bestD {
					bestD, best = d, k
				}
			}
			pimg.SetColorIndex(x, y, uint8(best))
		}
	}
	var gb bytes.Buffer
	must(gif.Encode(&gb, pimg, nil))
	sec[sGIF] = gb.Bytes()

	sec[sTmplText] = []byte("Dear {{.user.name}},\n{{range .items}} - {{.name}}: {{.count}}\n{{end}}{{if .active}}Active{{else}}Inactive{{end}}\n")
	sec[sTmplHTML] = []byte("<h1>{{.title}}</h1>{{range .items}}<p>{{.name}} {{.count}}</p>{{end}}")
	sec[sTmplData] = []byte(`{"title":"<b>Hello</b>","user":{"name":"Ann & Bob"},"active":true,"items":[{"name":"one","count":1},{"name":"two","count":2},{"name":"three","count":3}]}`)

	var urls bytes.Buffer
	for i := range 256 {
		fmt.Fprintf(&urls, "https://user%d@example.com:%d/a/b/../c/file%d.txt?x=%d&y=two#top\n", i%7, 8000+i, i, i)
	}
	sec[sURLs] = urls.Bytes()

	var mails bytes.Buffer
	for i := range 256 {
		fmt.Fprintf(&mails, "user%d@example.com\n", i)
	}
	sec[sMails] = mails.Bytes()

	sec[sHeaders] = []byte("Content-Type: text/plain\r\nContent-Length: 123\r\nX-Test: value\r\nX-Another: second\r\n\r\n")

	var ips bytes.Buffer
	for i := range 256 {
		if i%4 == 0 {
			fmt.Fprintf(&ips, "2001:db8::%x\n", i+1)
		} else {
			fmt.Fprintf(&ips, "192.168.%d.%d\n", i/64, i%64+1)
		}
	}
	sec[sIPs] = ips.Bytes()

	sec[sMime] = []byte("=?UTF-8?B?SGVsbG8gV29ybGQ=?= =?UTF-8?Q?caf=C3=A9?=")

	var mb bytes.Buffer
	mw := multipart.NewWriter(&mb)
	boundary := "----SaruBenchBoundary"
	must(mw.SetBoundary(boundary))
	must(mw.WriteField("name", "Ann Lee"))
	must(mw.WriteField("note", "hello world"))
	fw, err := mw.CreateFormFile("file", "hello.txt")
	must(err)
	_, err = fw.Write([]byte("hello file contents\n"))
	must(err)
	must(mw.Close())
	sec[sMultipart] = mb.Bytes()
	sec[sBoundary] = []byte(boundary)

	sec[sSAText] = text[:32768]
	uid := det("uuid", 16)
	uid[6] = 0x40 | uid[6]&0x0f
	uid[8] = 0x80 | uid[8]&0x3f
	sec[sUUID] = uid
	sec[sUUIDStr] = []byte(fmt.Sprintf("%x-%x-%x-%x-%x", uid[0:4], uid[4:6], uid[6:8], uid[8:10], uid[10:16]))

	var paths bytes.Buffer
	for i := range 256 {
		fmt.Fprintf(&paths, "/a/b/../c/./file%d.txt\n", i)
	}
	sec[sPaths] = paths.Bytes()

	// Crypto inputs.
	key := det("aes-key", 32)
	nonce := det("gcm-nonce", 12)
	iv := det("cbc-iv", 16)
	sec[sKey32], sec[sNonce12], sec[sIV16] = key, nonce, iv
	block, err := aes.NewCipher(key)
	must(err)
	gcm, err := cipher.NewGCM(block)
	must(err)
	sec[sGCM64] = gcm.Seal(nil, nonce, text[:64], nil)
	sec[sGCM1M] = gcm.Seal(nil, nonce, text, nil)
	// Raw CBC over the whole text, whose length is a multiple of 16.
	cbcOut := make([]byte, len(text))
	cipher.NewCBCEncrypter(block, iv).CryptBlocks(cbcOut, text)
	sec[sCBC1M] = cbcOut

	edSeed := det("ed25519-seed", 32)
	edPriv2 := ed25519.NewKeyFromSeed(edSeed)
	edPub := edPriv2.Public().(ed25519.PublicKey)
	sec[sEdSeed] = edSeed
	sec[sEdPub] = edPub
	sec[sEdSig] = ed25519.Sign(edPriv2, text[:1024])

	// ECDSA P-256 and P-384.
	p256Key, err := ecdsa.GenerateKey(elliptic.P256(), newDet("ecdsa-p256"))
	must(err)
	p256Secret := padBig(p256Key.D, 32)
	p256Pub := append([]byte{4}, append(padBig(p256Key.X, 32), padBig(p256Key.Y, 32)...)...)
	p256Sum := sha256.Sum256([]byte("digest-p256"))
	p256Digest := p256Sum[:]
	p256R, p256S, err := ecdsa.Sign(newDet("ecdsa-p256-sign"), p256Key, p256Digest)
	must(err)
	sec[sEc256Secret], sec[sEc256Pub], sec[sEc256Digest] = p256Secret, p256Pub, p256Digest
	sec[sEc256R], sec[sEc256S], sec[sEc256Chance] = padBig(p256R, 32), padBig(p256S, 32), det("ecdsa-p256-chance", 32)

	p384Key, err := ecdsa.GenerateKey(elliptic.P384(), newDet("ecdsa-p384"))
	must(err)
	p384Secret := padBig(p384Key.D, 48)
	p384Pub := append([]byte{4}, append(padBig(p384Key.X, 48), padBig(p384Key.Y, 48)...)...)
	p384Hash := sha512.Sum384([]byte("digest-p384"))
	p384Digest := p384Hash[:]
	p384R, p384S, err := ecdsa.Sign(newDet("ecdsa-p384-sign"), p384Key, p384Digest)
	must(err)
	sec[sEc384Secret], sec[sEc384Pub], sec[sEc384Digest] = p384Secret, p384Pub, p384Digest
	sec[sEc384R], sec[sEc384S], sec[sEc384Chance] = padBig(p384R, 48), padBig(p384S, 48), det("ecdsa-p384-chance", 32)

	// ECDH.
	xPriv, err := ecdh.X25519().GenerateKey(newDet("ecdh-x-a"))
	must(err)
	xPeer, err := ecdh.X25519().GenerateKey(newDet("ecdh-x-b"))
	must(err)
	sec[sEcdhXSecret], sec[sEcdhXPub] = xPriv.Bytes(), xPeer.PublicKey().Bytes()
	pPriv, err := ecdh.P256().GenerateKey(newDet("ecdh-p-a"))
	must(err)
	pPeer, err := ecdh.P256().GenerateKey(newDet("ecdh-p-b"))
	must(err)
	sec[sEcdhPSecret], sec[sEcdhPPub] = pPriv.Bytes(), pPeer.PublicKey().Bytes()

	// RSA 2048.
	rsaKey, err := rsa.GenerateKey(newDet("rsa-2048"), 2048)
	must(err)
	rsaKey.Precompute()
	sec[sRsaN] = padBig(rsaKey.N, 256)
	sec[sRsaE] = []byte{1, 0, 1}
	sec[sRsaP] = padBig(rsaKey.Primes[0], 128)
	sec[sRsaQ] = padBig(rsaKey.Primes[1], 128)
	sec[sRsaDP] = padBig(rsaKey.Precomputed.Dp, 128)
	sec[sRsaDQ] = padBig(rsaKey.Precomputed.Dq, 128)
	sec[sRsaQInv] = padBig(rsaKey.Precomputed.Qinv, 128)
	rsaSum := sha256.Sum256([]byte("rsa-digest"))
	rsaDigest := rsaSum[:]
	sec[sRsaDigest] = rsaDigest
	sec[sRsaSalt] = det("rsa-salt", 32)
	rsaSig, err := rsa.SignPSS(newDet("rsa-sign"), rsaKey, crypto.SHA256, rsaDigest, &rsa.PSSOptions{SaltLength: rsa.PSSSaltLengthEqualsHash})
	must(err)
	sec[sRsaSig] = rsaSig

	// ML-KEM-768.
	mlkemSeed := det("mlkem-seed", 64)
	dk, err := mlkem.NewDecapsulationKey768(mlkemSeed)
	must(err)
	_, ct := dk.EncapsulationKey().Encapsulate()
	sec[sMlkemSeed], sec[sMlkemCT] = mlkemSeed, ct

	// ML-DSA-65.
	mldsaSeed := det("mldsa-seed", 32)
	msk, err := mldsa.NewPrivateKey(mldsa.MLDSA65(), mldsaSeed)
	must(err)
	mmsg := text[:64]
	msig, err := msk.SignDeterministic(mmsg, &mldsa.Options{})
	must(err)
	sec[sMldsaSeed] = mldsaSeed
	sec[sMldsaPub] = msk.PublicKey().Bytes()
	sec[sMldsaMsg] = mmsg
	sec[sMldsaChance] = det("mldsa-chance", 32)
	sec[sMldsaSig] = msig

	// Big integer inputs, as decimal text.
	bigDigits := func(seed string, n int) []byte {
		r := rand.New(rand.NewPCG(uint64(len(seed)), 0x9e3779b97f4a7c15))
		out := make([]byte, n)
		out[0] = byte('1' + r.IntN(9))
		for i := 1; i < n; i++ {
			out[i] = byte('0' + r.IntN(10))
		}
		return out
	}
	sec[sBig1000A] = bigDigits("big1000a", 1000)
	sec[sBig1000B] = bigDigits("big1000b", 1000)
	sec[sBig100000A] = bigDigits("big100000a", 100000)
	sec[sBig100000B] = bigDigits("big100000b", 100000)
	sec[sBigDivA] = bigDigits("bigdiva", 2000)
	sec[sBigDivB] = bigDigits("bigdivb", 1000)
	sec[sBigModA] = bigDigits("bigmoda", 78)
	sec[sBigModB] = bigDigits("bigmodb", 78)
	sec[sBigModM] = bigDigits("bigmodm", 78)
	sec[sChaChaSeed] = det("chacha-seed", 32)
	sec[sRsaD] = padBig(rsaKey.D, 256)
	sec[sBacktrack] = append(bytes.Repeat([]byte("a"), 100000), "bc"...)

	// A PEM certificate, for the pem read benchmark.
	sec[sCert] = pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: sec[sCert]})
	// The certificate itself is the DER inside it; parse once more for x509.
	blockPEM, _ := pem.Decode(sec[sCert])
	der := blockPEM.Bytes
	sec[sCert] = der

	return sec
}

func abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

func writeInput(path string, sec [][]byte) {
	var out bytes.Buffer
	out.Write(u32(uint32(len(sec))))
	offset := 4 + 4*len(sec)
	for _, s := range sec {
		out.Write(u32(uint32(offset)))
		offset += 4 + len(s)
	}
	for _, s := range sec {
		out.Write(u32(uint32(len(s))))
		out.Write(s)
	}
	must(os.WriteFile(path, out.Bytes(), 0o644))
}

type result struct {
	us       int64
	checksum string
	size     int64
	hasSize  bool
}

func run(exe string, which, times int, input string) result {
	r, err := tryRun(exe, which, times, input)
	must(err)
	return r
}

func tryRun(exe string, which, times int, input string) (result, error) {
	c := exec.Command(exe, strconv.Itoa(which), strconv.Itoa(times), input)
	out, err := c.Output()
	if err != nil {
		var ee *exec.ExitError
		if errors.As(err, &ee) {
			return result{}, fmt.Errorf("%s %d %d: %w", exe, which, times, err)
		}
		return result{}, err
	}
	f := strings.Fields(string(out))
	if len(f) < 2 {
		return result{}, fmt.Errorf("%s %d: bad output %q", exe, which, string(out))
	}
	us, err := strconv.ParseInt(f[0], 10, 64)
	if err != nil {
		return result{}, err
	}
	r := result{us: us, checksum: f[1]}
	if len(f) >= 3 {
		if r.size, err = strconv.ParseInt(f[2], 10, 64); err != nil {
			return result{}, err
		}
		r.hasSize = true
	}
	return r, nil
}

func same(b bench, s, g result) {
	if s.checksum != g.checksum {
		must(fmt.Errorf("%s %s: checksum differs: Saru %s, Go %s", b.module, b.what, s.checksum, g.checksum))
	}
	if b.size && (!s.hasSize || !g.hasSize) {
		must(fmt.Errorf("%s %s: missing size", b.module, b.what))
	}
}

func calibrate(saruExe, goExe string, b bench, input string, target int64) int {
	times := 1
	var best int64
	for attempt := range 5 {
		s := run(saruExe, b.which, times, input)
		g := run(goExe, b.which, times, input)
		same(b, s, g)
		best = max(s.us, g.us)
		if best >= target*1000/2 && best <= target*4000 {
			break
		}
		if best == 0 {
			times *= 1000
		} else {
			want := int64(times) * target * 1000 / best
			if want < 1 {
				want = 1
			}
			if want < int64(times)*2 && want > int64(times)/2 {
				want = int64(times) * 2
			}
			times = int(want)
		}
		if times > 1000000000 {
			times = 1000000000
		}
		if attempt == 4 {
			break
		}
	}
	_ = best
	return times
}

func matches(b bench, filters []string) bool {
	if len(filters) == 0 {
		return true
	}
	for _, f := range filters {
		if f == b.module || strings.HasPrefix(b.module, f+"/") {
			return true
		}
	}
	return false
}

// choose gives the items of some modules, or of those the ones of a part. Neighbours in the
// list take about as long, so each part gets every so many.
func choose(all []bench, filters []string, part string) ([]bench, error) {
	of, parts := 0, 1
	if part != "" {
		if n, err := fmt.Sscanf(part, "%d/%d", &of, &parts); n != 2 || err != nil || of < 0 || of >= parts {
			return nil, fmt.Errorf("-part is %q, and not such as 0/3", part)
		}
	}
	var out []bench
	i := 0
	for _, b := range all {
		if !matches(b, filters) {
			continue
		}
		if i%parts == of {
			out = append(out, b)
		}
		i++
	}
	return out, nil
}

func fmtTime(b bench, times int, us int64) string {
	if b.unit == "MB/s" && b.bytes > 0 {
		mbps := float64(b.bytes) * float64(times) / (float64(us) / 1e6) / (1 << 20)
		return fmt.Sprintf("%.1f MB/s", mbps)
	}
	ns := float64(us) * 1000 / float64(times)
	if ns < 1000 {
		return fmt.Sprintf("%.1f ns", ns)
	}
	if ns < 1e6 {
		return fmt.Sprintf("%.2f µs", ns/1000)
	}
	return fmt.Sprintf("%.2f ms", ns/1e6)
}

func main() {
	saru := flag.String("saru", "saru", "path to the Saru compiler")
	rounds := flag.Int("n", 9, "number of rounds for each item")
	target := flag.Int64("target", 100, "target milliseconds for one round")
	data := flag.String("data", "", "only write the input of the programs to this file, as for saru perf")
	old := flag.String("old", "", "compare with the library of this checkout, and not with Go")
	new := flag.String("new", ".", "the checkout that is compared with the one in -old")
	slower := flag.String("slower", "", "with -old, add what has become slower to this file")
	part := flag.String("part", "", "only a part of the items, such as every third for 0/3")
	flag.Parse()
	chosen, err := choose(benches, flag.Args(), *part)
	must(err)
	if *old != "" {
		must(twoVersions(*old, *new, *slower, *rounds, *target, chosen))
		return
	}
	if *data != "" {
		writeInput(*data, buildSections())
		return
	}

	dir, err := os.MkdirTemp("", "saru-library")
	must(err)
	defer os.RemoveAll(dir)

	here := filepath.Join("bench", "library")
	saruExe := filepath.Join(dir, "saru-bench")
	goExe := filepath.Join(dir, "go-bench")

	cmd := exec.Command(*saru, "build", "-o", saruExe, filepath.Join(here, "saru"), "library")
	cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
	must(cmd.Run())

	gofiles, err := filepath.Glob(filepath.Join(here, "go", "*.go"))
	must(err)
	args := append([]string{"build", "-o", goExe}, gofiles...)
	cmd = exec.Command("go", args...)
	cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
	must(cmd.Run())

	sec := buildSections()
	// Fill in byte counts for benchmarks that report throughput on a section.
	for i := range benches {
		switch benches[i].which {
		case 70, 72, 73, 74, 122:
			benches[i].bytes = int64(len(sec[map[int]int{70: sJSON, 72: sJSON, 73: sXML, 74: sCSV, 122: sMultipart}[benches[i].which]]))
		case 95:
			benches[i].bytes = int64(len(sec[sTar]))
		case 97:
			benches[i].bytes = int64(len(sec[sZip]))
		}
	}
	input := filepath.Join(dir, "input.bin")
	writeInput(input, sec)

	chosen, err = choose(benches, flag.Args(), *part) // with their bytes
	must(err)
	hasSize := slices.ContainsFunc(chosen, func(b bench) bool { return b.size })

	head := "| Module | What | Saru | Go | Against Go |"
	sep := "|---|---|---|---|---|"
	if hasSize {
		head += " Size (Saru / Go) |"
		sep += "---|"
	}
	fmt.Println(head)
	fmt.Println(sep)

	prod := 0.0
	count := 0
	for _, b := range chosen {
		times := calibrate(saruExe, goExe, b, input, *target)
		var bestS, bestG result
		for r := range *rounds {
			var s, g result
			if r%2 == 0 {
				s = run(saruExe, b.which, times, input)
				g = run(goExe, b.which, times, input)
			} else {
				g = run(goExe, b.which, times, input)
				s = run(saruExe, b.which, times, input)
			}
			same(b, s, g)
			if r == 0 {
				bestS, bestG = s, g
			}
			if s.us < bestS.us {
				bestS = s
			}
			if g.us < bestG.us {
				bestG = g
			}
		}
		ratio := float64(bestG.us) / float64(bestS.us)
		if bestS.us == 0 {
			ratio = 1
		}
		verdict := fmt.Sprintf("%.2fx", ratio)
		if ratio < 0.95 {
			verdict += ", behind"
		}
		line := fmt.Sprintf("| %s | %s | %s | %s | %s |", b.module, b.what,
			fmtTime(b, times, bestS.us), fmtTime(b, times, bestG.us), verdict)
		if hasSize {
			if b.size {
				line += fmt.Sprintf(" %d / %d |", bestS.size, bestG.size)
			} else {
				line += " - / - |"
			}
		}
		fmt.Println(line)
		if ratio > 0 {
			prod += math.Log(ratio)
			count++
		}
	}
	if count > 0 {
		fmt.Printf("\nGeometric mean against Go: %.2fx over %d items.\n", math.Exp(prod/float64(count)), count)
	}
	fmt.Println("\nSkipped: container/tree (Go standard library has no ordered tree).")
}
