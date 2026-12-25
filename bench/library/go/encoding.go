package main

import (
	"bytes"
	"encoding/asn1"
	"encoding/base64"
	"encoding/binary"
	"encoding/csv"
	"encoding/hex"
	"encoding/json/jsontext"
	"encoding/json/v2"
	"encoding/pem"
	"encoding/xml"
	"io"
	"strconv"
)

type jsonItem struct {
	ID     int      `json:"id"`
	Name   string   `json:"name"`
	Score  int      `json:"score"`
	Active bool     `json:"active"`
	Tags   []string `json:"tags"`
}

func jsonReadHash(h int, items []jsonItem) int {
	for _, it := range items {
		h = mix(h, it.ID)
		h = mixBytes(h, []byte(it.Name))
		h = mix(h, it.Score)
		if it.Active {
			h = mix(h, 1)
		} else {
			h = mix(h, 0)
		}
		h = mix(h, len(it.Tags))
		for _, t := range it.Tags {
			h = mixBytes(h, []byte(t))
		}
	}
	return h
}

type xmlItem struct {
	ID    int    `xml:"id,attr"`
	Name  string `xml:"name"`
	Price int    `xml:"price"`
}

type xmlCatalog struct {
	Items []xmlItem `xml:"item"`
}

func encodingBench(which, times int, sec [][]byte) result {
	switch which {
	case 70:
		us, h := benchLoop(times, func(k int) int {
			var items []jsonItem
			if err := json.Unmarshal(sec[sJSON], &items); err != nil {
				return -1
			}
			return jsonReadHash(0, items)
		})
		return result{us: us, checksum: h}
	case 71:
		var items []jsonItem
		must(json.Unmarshal(sec[sJSON], &items))
		us, h := benchLoop(times, func(k int) int {
			out, err := json.Marshal(items)
			if err != nil {
				return -1
			}
			return mixBytes(0, out)
		})
		return result{us: us, checksum: h}
	case 72:
		us, h := benchLoop(times, func(k int) int {
			dec := jsontext.NewDecoder(bytes.NewReader(sec[sJSON]))
			hh := 0
			for {
				tok, err := dec.ReadToken()
				if err == io.EOF {
					break
				}
				if err != nil {
					return -1
				}
				code := 0
				switch tok.Kind() {
				case 'n':
					code = 0
				case 't', 'f':
					code = 1
				case '0':
					code = 2
				case '"':
					code = 3
				case '[':
					code = 4
				case ']':
					code = 5
				case '{':
					code = 6
				case '}':
					code = 7
				}
				hh = mix(hh, code)
				switch tok.Kind() {
				case 't', 'f':
					if tok.Bool() {
						hh = mix(hh, 1)
					} else {
						hh = mix(hh, 0)
					}
				case '0', '"':
					hh = mix(hh, len(tok.String()))
				}
			}
			return hh
		})
		return result{us: us, checksum: h}
	case 73:
		us, h := benchLoop(times, func(k int) int {
			var c xmlCatalog
			if err := xml.Unmarshal(sec[sXML], &c); err != nil {
				return -1
			}
			hh := mix(0, len(c.Items))
			for _, it := range c.Items {
				hh = mix(hh, it.ID)
				hh = mixBytes(hh, []byte(it.Name))
				hh = mix(hh, it.Price)
			}
			return hh
		})
		return result{us: us, checksum: h}
	case 74:
		us, h := benchLoop(times, func(k int) int {
			r := csv.NewReader(bytes.NewReader(sec[sCSV]))
			hh := 0
			n := 0
			for {
				rec, err := r.Read()
				if err == io.EOF {
					break
				}
				if err != nil {
					return -1
				}
				n++
				for _, f := range rec {
					hh = mixBytes(hh, []byte(f))
				}
			}
			return mix(hh, n)
		})
		return result{us: us, checksum: h}
	case 75:
		r := csv.NewReader(bytes.NewReader(sec[sCSV]))
		rows, err := r.ReadAll()
		must(err)
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			w := csv.NewWriter(&buf)
			must(w.WriteAll(rows))
			return mixBytes(0, buf.Bytes())
		})
		return result{us: us, checksum: h}
	case 76:
		text := sec[sText]
		us, h := benchLoop(times, func(k int) int {
			return mixBytes(0, []byte(base64.StdEncoding.EncodeToString(text)))
		})
		return result{us: us, checksum: h}
	case 77:
		text := sec[sText]
		enc := base64.StdEncoding.EncodeToString(text)
		us, h := benchLoop(times, func(k int) int {
			out, err := base64.StdEncoding.DecodeString(enc)
			if err != nil {
				return -1
			}
			return mixBytes(0, out)
		})
		return result{us: us, checksum: h}
	case 78:
		text := sec[sText]
		us, h := benchLoop(times, func(k int) int {
			return mixBytes(0, []byte(hex.EncodeToString(text)))
		})
		return result{us: us, checksum: h}
	case 79:
		text := sec[sText]
		enc := hex.EncodeToString(text)
		us, h := benchLoop(times, func(k int) int {
			out, err := hex.DecodeString(enc)
			if err != nil {
				return -1
			}
			return mixBytes(0, out)
		})
		return result{us: us, checksum: h}
	case 80:
		us, h := benchLoop(times, func(k int) int {
			buf := make([]byte, 0, 4096*10)
			var tmp [binary.MaxVarintLen64]byte
			for i := range 4096 {
				v := uint64(i*7919%1000000000) + 17
				n := binary.PutUvarint(tmp[:], v)
				buf = append(buf, tmp[:n]...)
			}
			return mixBytes(0, buf)
		})
		return result{us: us, checksum: h}
	case 81:
		s := sec[sVarint]
		us, h := benchLoop(times, func(k int) int {
			sum := 0
			rest := s
			for len(rest) > 0 {
				v, n := binary.Uvarint(rest)
				if n <= 0 {
					return -1
				}
				sum = (sum + int(v%mod)) % mod
				rest = rest[n:]
			}
			return sum
		})
		return result{us: us, checksum: h}
	case 82:
		der := sec[sCert]
		us, h := benchLoop(times, func(k int) int {
			out := pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der})
			return mixBytes(0, out)
		})
		return result{us: us, checksum: h}
	case 83:
		der := sec[sCert]
		pemBytes := pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der})
		us, h := benchLoop(times, func(k int) int {
			b, _ := pem.Decode(pemBytes)
			if b == nil {
				return -1
			}
			return mixBytes(0, b.Bytes)
		})
		return result{us: us, checksum: h}
	case 84:
		der := sec[sCert]
		us, h := benchLoop(times, func(k int) int {
			rest := der
			hh := 0
			for len(rest) > 0 {
				var rv asn1.RawValue
				var err error
				rest, err = asn1.Unmarshal(rest, &rv)
				if err != nil {
					return -1
				}
				kind := int(rv.Class)<<6 | rv.Tag
				if rv.IsCompound {
					kind |= 0x20
				}
				hh = mix(hh, kind)
				hh = mix(hh, len(rv.FullBytes))
				hh = mix(hh, len(rv.Bytes))
			}
			return hh
		})
		return result{us: us, checksum: h}
	case 85:
		der := sec[sCert]
		us, h := benchLoop(times, func(k int) int {
			c, err := parseCert(der)
			if err != nil {
				return -1
			}
			hh := mix(0, int(c.NotBefore.Unix()%mod))
			hh = mix(hh, int(c.NotAfter.Unix()%mod))
			hh = mix(hh, len(c.DNSNames))
			for _, d := range c.DNSNames {
				hh = mixBytes(hh, []byte(d))
			}
			return hh
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

var _ = strconv.Itoa
