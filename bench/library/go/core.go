package main

import (
	"bytes"
	"encoding/binary"
	"hash/adler32"
	"hash/crc32"
	"hash/crc64"
	"hash/fnv"
	"math"
	"math/big"
	"math/bits"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

func uint32s(b []byte) []uint32 {
	out := make([]uint32, len(b)/4)
	for i := range out {
		out[i] = binary.BigEndian.Uint32(b[4*i:])
	}
	return out
}

func intsOf(b []byte) []int {
	u := uint32s(b)
	out := make([]int, len(u))
	for i, v := range u {
		out[i] = int(v)
	}
	return out
}

func floatsOf(b []byte) []float64 {
	out := make([]float64, len(b)/8)
	for i := range out {
		out[i] = math.Float64frombits(binary.BigEndian.Uint64(b[8*i:]))
	}
	return out
}

func wordsOf(b []byte) []string {
	out := make([]string, len(b)/8)
	for i := range out {
		out[i] = string(b[8*i : 8*i+8])
	}
	return out
}

func linesOf(b []byte) []string {
	s := string(b)
	s = strings.TrimSuffix(s, "\n")
	return strings.Split(s, "\n")
}

func sliceBench(which, times int, sec [][]byte) result {
	switch which {
	case 1, 2:
		var src []byte
		if which == 1 {
			src = sec[sIntRand]
		} else {
			src = sec[sIntSorted]
		}
		base := intsOf(src)
		us, h := benchLoop(times, func(k int) int {
			a := append([]int(nil), base...)
			slices.Sort(a)
			hh := mix(0, a[k%len(a)])
			return mix(hh, a[(k+7919)%len(a)])
		})
		return result{us: us, checksum: h}
	case 3:
		base := floatsOf(sec[sFloats])
		us, h := benchLoop(times, func(k int) int {
			a := append([]float64(nil), base...)
			slices.Sort(a)
			hh := mixQuant(0, a[k%len(a)])
			return mixQuant(hh, a[(k+7919)%len(a)])
		})
		return result{us: us, checksum: h}
	case 4:
		base := wordsOf(sec[sWords])
		us, h := benchLoop(times, func(k int) int {
			a := append([]string(nil), base...)
			slices.Sort(a)
			return mixBytes(0, []byte(a[k%len(a)]))
		})
		return result{us: us, checksum: h}
	case 5:
		a := intsOf(sec[sIntSorted])
		us, h := benchLoop(times, func(k int) int {
			x := (k * 7919) % 1000000000
			at, _ := slices.BinarySearch(a, x)
			return at
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func mapBench(which, times int, sec [][]byte) result {
	switch which {
	case 6, 7:
		keys := intsOf(sec[sIntRand])
		if which == 6 {
			us, h := benchLoop(times, func(k int) int {
				m := make(map[int]int, 4096)
				off := (k * 4096) % (len(keys) - 4096)
				for i := range 4096 {
					m[keys[off+i]] = i
				}
				return len(m) ^ m[keys[off]]
			})
			return result{us: us, checksum: h}
		}
		m := make(map[int]int, 100000)
		for i := 0; i < 100000; i++ {
			m[keys[i]] = i
		}
		us, h := benchLoop(times, func(k int) int {
			sum := 0
			off := (k * 4096) % (len(keys) - 4096)
			for i := range 4096 {
				sum = (sum + safeMod(m[keys[off+i]])) % mod
			}
			return sum
		})
		return result{us: us, checksum: h}
	case 8, 9:
		words := wordsOf(sec[sWords])
		if which == 8 {
			us, h := benchLoop(times, func(k int) int {
				m := make(map[string]int, 4096)
				off := (k * 4096) % (len(words) - 4096)
				for i := range 4096 {
					m[words[off+i]] = i
				}
				return len(m) ^ m[words[off]]
			})
			return result{us: us, checksum: h}
		}
		m := make(map[string]int, 100000)
		for i := 0; i < 100000; i++ {
			m[words[i]] = i
		}
		us, h := benchLoop(times, func(k int) int {
			sum := 0
			off := (k * 4096) % (len(words) - 4096)
			for i := range 4096 {
				sum = (sum + safeMod(m[words[off+i]])) % mod
			}
			return sum
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func stringBench(which, times int, sec [][]byte) result {
	text := sec[sText]
	switch which {
	case 12:
		us, h := benchLoop(times, func(k int) int {
			return strings.Index(string(text), "needle")
		})
		return result{us: us, checksum: h}
	case 13:
		s := string(text)
		us, h := benchLoop(times, func(k int) int {
			parts := strings.Split(s, " ")
			total := 0
			for _, p := range parts {
				total = (total + len(p)) % mod
			}
			return len(parts) ^ total
		})
		return result{us: us, checksum: h}
	case 14:
		s := string(text)
		us, h := benchLoop(times, func(k int) int {
			out := strings.ReplaceAll(s, "abc", "wxyz")
			return mixBytes(0, []byte(out))
		})
		return result{us: us, checksum: h}
	case 15:
		s := string(text)
		us, h := benchLoop(times, func(k int) int {
			return mixBytes(0, []byte(strings.ToUpper(s)))
		})
		return result{us: us, checksum: h}
	case 16:
		s := string(text)
		us, h := benchLoop(times, func(k int) int {
			t := strings.TrimSpace(s)
			parts := strings.Fields(t)
			total := 0
			for _, p := range parts {
				total = (total + len(p)) % mod
			}
			return len(parts) ^ total
		})
		return result{us: us, checksum: h}
	case 17:
		s := string(text)
		up := strings.ToUpper(s)
		us, h := benchLoop(times, func(k int) int {
			if strings.EqualFold(s, up) {
				return 1
			}
			return 0
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func strconvBench(which, times int, sec [][]byte) result {
	switch which {
	case 18:
		lines := linesOf(sec[sIntTexts])
		us, h := benchLoop(times, func(k int) int {
			v, err := strconv.ParseInt(lines[k%len(lines)], 10, 64)
			if err != nil {
				return -1
			}
			return int(v)
		})
		return result{us: us, checksum: h}
	case 19:
		ints := intsOf(sec[sIntRand])
		us, h := benchLoop(times, func(k int) int {
			s := strconv.FormatInt(int64(ints[k%len(ints)]), 10)
			return mixBytes(0, []byte(s))
		})
		return result{us: us, checksum: h}
	case 20:
		lines := linesOf(sec[sFloatTexts])
		us, h := benchLoop(times, func(k int) int {
			f, err := strconv.ParseFloat(lines[k%len(lines)], 64)
			if err != nil {
				return -1
			}
			return mixQuant(0, f)
		})
		return result{us: us, checksum: h}
	case 21:
		floats := floatsOf(sec[sFloats])
		us, h := benchLoop(times, func(k int) int {
			s := strconv.FormatFloat(floats[k%len(floats)], 'g', -1, 64)
			return mixBytes(0, []byte(s))
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func utf8Bench(which, times int, sec [][]byte) result {
	b := sec[sUTF8]
	switch which {
	case 22:
		us, h := benchLoop(times, func(k int) int {
			if utf8.Valid(b) {
				return 1
			}
			return 0
		})
		return result{us: us, checksum: h}
	case 23:
		us, h := benchLoop(times, func(k int) int {
			return utf8.RuneCount(b)
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func mathBench(which, times int, sec [][]byte) result {
	xs := floatsOf(sec[sFloats])
	switch which {
	case 24:
		us, h := benchLoop(times, func(k int) int {
			return mixQuant(0, math.Sin(xs[k%len(xs)]))
		})
		return result{us: us, checksum: h}
	case 25:
		us, h := benchLoop(times, func(k int) int {
			return mixQuant(0, math.Exp(xs[k%len(xs)]))
		})
		return result{us: us, checksum: h}
	case 26:
		us, h := benchLoop(times, func(k int) int {
			return mixQuant(0, math.Log(xs[k%len(xs)]))
		})
		return result{us: us, checksum: h}
	case 27:
		us, h := benchLoop(times, func(k int) int {
			return mixQuant(0, math.Pow(xs[k%len(xs)], xs[(k*31+7)%len(xs)]))
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func bigBench(which, times int, sec [][]byte) result {
	parse := func(i int) *big.Int {
		z, ok := new(big.Int).SetString(string(sec[i]), 10)
		if !ok {
			panic("bad big int")
		}
		return z
	}
	switch which {
	case 28:
		a, b := parse(sBig1000A), parse(sBig1000B)
		us, h := benchLoop(times, func(k int) int {
			z := new(big.Int).Mul(a, b)
			return mixBytes(0, []byte(z.String()))
		})
		return result{us: us, checksum: h}
	case 29:
		a, b := parse(sBig100000A), parse(sBig100000B)
		us, h := benchLoop(times, func(k int) int {
			z := new(big.Int).Mul(a, b)
			return len(z.Bytes())
		})
		return result{us: us, checksum: h}
	case 30:
		a, b := parse(sBigDivA), parse(sBigDivB)
		us, h := benchLoop(times, func(k int) int {
			q, r := new(big.Int).QuoRem(a, b, new(big.Int))
			return len(q.Bytes()) ^ len(r.Bytes())
		})
		return result{us: us, checksum: h}
	case 31:
		a := parse(sBig1000A)
		us, h := benchLoop(times, func(k int) int {
			return mixBytes(0, []byte(a.Text(10)))
		})
		return result{us: us, checksum: h}
	case 32:
		a, n, m := parse(sBigModA), parse(sBigModB), parse(sBigModM)
		us, h := benchLoop(times, func(k int) int {
			z := new(big.Int).Exp(a, n, m)
			return mixBytes(0, []byte(z.Text(10)))
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func randBench(which, times int, sec [][]byte) result {
	switch which {
	case 33:
		us, h := benchLoop(times, func(k int) int {
			r := rand.New(rand.NewPCG(0x123456789abcdef0, 0x0fedcba987654321))
			hh := 0
			for range 1024 {
				hh = mixUint(hh, r.Uint64())
			}
			return hh
		})
		return result{us: us, checksum: h}
	case 34:
		var seed [32]byte
		copy(seed[:], sec[sChaChaSeed])
		us, h := benchLoop(times, func(k int) int {
			r := rand.NewChaCha8(seed)
			hh := 0
			for range 1024 {
				hh = mixUint(hh, r.Uint64())
			}
			return hh
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func bitsBench(which, times int, sec [][]byte) result {
	ints := intsOf(sec[sIntRand])
	switch which {
	case 35:
		us, h := benchLoop(times, func(k int) int {
			sum := 0
			off := (k * 1024) % (len(ints) - 1024)
			for i := range 1024 {
				sum += bits.OnesCount64(uint64(ints[off+i]) * 0x9e3779b97f4a7c15)
			}
			return sum
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func hashBench(which, times int, sec [][]byte) result {
	b := sec[sText]
	switch which {
	case 36:
		us, h := benchLoop(times, func(k int) int { return int(crc32.ChecksumIEEE(b)) })
		return result{us: us, checksum: h}
	case 37:
		tab := crc64.MakeTable(crc64.ECMA)
		us, h := benchLoop(times, func(k int) int { return int(crc64.Checksum(b, tab) % mod) })
		return result{us: us, checksum: h}
	case 38:
		us, h := benchLoop(times, func(k int) int { return int(adler32.Checksum(b)) })
		return result{us: us, checksum: h}
	case 39:
		us, h := benchLoop(times, func(k int) int {
			f := fnv.New64a()
			_, _ = f.Write(b)
			return int(f.Sum64() % mod)
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

var _ = bytes.Equal
