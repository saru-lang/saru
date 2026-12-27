package toolchain

import (
	"bytes"
	"cmp"
	"compress/flate"
	"compress/gzip"
	"compress/zlib"
	"encoding/binary"
	"fmt"
	pixels "image"
	"image/color"
	"image/jpeg"
	"image/png"
	"io"
	"math"
	"math/big"
	mathrand "math/rand"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// parts runs f of a program with data as its input, and gives the parts of what
// it writes, each of which has its length ahead.
func parts(t *testing.T, code string, data []byte) [][]byte {
	t.Helper()
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, data, 0o644); err != nil {
		t.Fatal(err)
	}
	exe := program(t, code+`
fn part(mut out: bytes, s: bytes):
    ensure true
    out.append(binary.toBig64(len(s), 4))
    out.append(s)
`, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	text, err := output(t, exe, file)
	if err != nil {
		t.Fatal(err, text)
	}
	out := []byte(strings.TrimSuffix(text, "\n"))
	var all [][]byte
	for len(out) >= 4 {
		n := int(binary.BigEndian.Uint32(out))
		if n > len(out)-4 {
			t.Fatalf("a part of %d bytes in %d", n, len(out)-4)
		}
		all = append(all, out[4:4+n])
		out = out[4+n:]
	}
	return all
}

const efforts = `use std::compress::flate
use std::compress::gzip
use std::compress::zlib
use std::encoding::binary

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) >= 0x1000000:
        return out
    part(mut out, flate.compressWith(s, flate.Fast))
    part(mut out, flate.compressWith(s, flate.Default))
    part(mut out, flate.compressWith(s, flate.Best))
    part(mut out, gzip.compressWith(s, flate.Fast))
    part(mut out, zlib.compressWith(s, flate.Best))
    return out
`

func TestEffortsGiveTheSameData(t *testing.T) {
	t.Parallel()
	r := mathrand.New(mathrand.NewSource(1))
	var b strings.Builder
	for b.Len() < 300000 {
		fmt.Fprintf(&b, "%s of %d, ", []string{"apples", "pears", "a lot of plums", "nuts"}[r.Intn(4)], r.Intn(5000))
	}
	data := []byte(b.String())
	all := parts(t, efforts, data)
	if len(all) != 5 {
		t.Fatal(len(all), "parts")
	}
	for i, s := range all {
		var from io.Reader
		var err error
		switch i {
		case 3:
			from, err = gzip.NewReader(bytes.NewReader(s))
		case 4:
			from, err = zlib.NewReader(bytes.NewReader(s))
		default:
			from = flate.NewReader(bytes.NewReader(s))
		}
		if err != nil {
			t.Fatal(i, err)
		}
		if got, err := io.ReadAll(from); err != nil || !bytes.Equal(got, data) {
			t.Errorf("part %d gives %d bytes back, %v", i, len(got), err)
		}
	}
	if fast, usual, best := len(all[0]), len(all[1]), len(all[2]); fast < usual || usual < best || best == fast {
		t.Errorf("the lengths are %d, %d and %d", fast, usual, best)
	}
}

const unforeseen = `use std::encoding::binary
use std::math::rand

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) != 32:
        return out
    mut r = rand.ChaCha8.new(s)
    for _ in range(1000):
        x = r.next()
        for j in range(8):
            b: u8 = (x >> 8 * j) & 0xff
            out.push(b)
    return out
`

func TestChaCha8IsThatOfGo(t *testing.T) {
	t.Parallel()
	seed := [32]byte([]byte("a seed that has thirty-two bytes"))
	r := rand.NewChaCha8(seed)
	var want []byte
	for range 1000 {
		want = binary.LittleEndian.AppendUint64(want, r.Uint64())
	}
	alike(t, unforeseen, seed[:], want)
}

const wideFloats = `use std::math::big
use std::strconv
use std::strings

fn show(mut out: bytes, x: big.Float):
    ensure true
    match x.format(40):
        case Some(s):
            out.append(s)
        case None:
            out.append("large")
    out.push(' ')

fn sums(mut out: bytes, a: view bytes, b: view bytes, bits: int):
    require 1 < bits < 5000
    ensure true
    x = big.parseFloat(a, bits)
    y = big.parseFloat(b, bits)
    if x is None or y is None:
        out.append("none\n")
        return
    p = x.value.clone()
    q = y.value.clone()
    mut r = p.clone()
    r.add(q)
    show(mut out, r)
    r = p.clone()
    r.subtract(q)
    show(mut out, r)
    r = p.clone()
    r.multiply(q)
    show(mut out, r)
    if q.whole.sign() != 0:
        r = p.clone()
        r.divide(q)
        show(mut out, r)
    if p.whole.sign() >= 0:
        r = p.clone()
        r.sqrt()
        show(mut out, r)
    out.push('\n')

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    lines = strings.split(s, '\n')
    for i in range(len(lines)):
        words = strings.split(lines[i], ' ')
        if len(words) == 3 and strconv.isNumber(words[2]):
            bits = strconv.number(words[2])
            if 1 < bits < 5000:
                sums(mut out, words[0], words[1], bits)
    return out
`

func TestWideFloatsAreThoseOfGo(t *testing.T) {
	t.Parallel()
	r := mathrand.New(mathrand.NewSource(5))
	var in, want strings.Builder
	for range 1500 {
		bits := uint(2 + r.Intn(200))
		one := func() string {
			s := fmt.Sprintf("%d.%de%d", r.Intn(100000), r.Intn(1000000000), r.Intn(60)-30)
			if r.Intn(3) == 0 {
				s = "-" + s
			}
			return s
		}
		a, b := one(), one()
		fmt.Fprintln(&in, a, b, bits)
		read := func(s string) *big.Float {
			x, _, err := big.ParseFloat(s, 10, bits, big.ToNearestEven)
			if err != nil {
				t.Fatal(err)
			}
			return x
		}
		// Go rounds as it reads powers of ten, which the exact fraction does not.
		exact := func(s string) *big.Float {
			q, ok := new(big.Rat).SetString(s)
			if !ok {
				t.Fatal(s)
			}
			return read("0").SetRat(q)
		}
		x, y := exact(a), exact(b)
		new_ := func() *big.Float { return new(big.Float).SetPrec(bits) }
		all := []*big.Float{new_().Add(x, y), new_().Sub(x, y), new_().Mul(x, y)}
		if y.Sign() != 0 {
			all = append(all, new_().Quo(x, y))
		}
		if x.Sign() >= 0 {
			all = append(all, new_().Sqrt(x))
		}
		for _, z := range all {
			fmt.Fprint(&want, z.Text('e', 39), " ")
		}
		want.WriteString("\n")
	}
	alike(t, wideFloats, []byte(in.String()), []byte(strings.TrimSuffix(want.String(), "\n")))
}

const pictures = `use std::encoding::binary
use std::image
use std::image::jpeg
use std::image::png

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) < 33 * 21 * 9 or len(s) >= 0x100000000:
        return out
    n = 33 * 21
    deep = image.Deep.fromPixels(33, 21, s[:8 * n].clone())
    gray = image.Gray.fromPixels(33, 21, s[8 * n:9 * n].clone())
    part(mut out, png.encodeDeep(deep))
    part(mut out, png.encodeGray(gray))
    part(mut out, jpeg.encodeGray(gray, 90))
    match png.decodeDeep(s[9 * n:], 10000):
        case Ok(p):
            part(mut out, p.pixels)
        case Err(_):
            part(mut out, "")
    return out
`

func TestDeepAndGrayPictures(t *testing.T) {
	t.Parallel()
	const wide, high = 33, 21
	r := mathrand.New(mathrand.NewSource(6))
	raw := make([]byte, wide*high*9)
	r.Read(raw[:wide*high*8])
	shade := raw[wide*high*8:]
	for i := range shade {
		shade[i] = byte(i%wide*4 + i/wide*5)
	}
	whole := &pixels.NRGBA64{Pix: raw[:wide*high*8], Stride: wide * 8, Rect: pixels.Rect(0, 0, wide, high)}
	var file bytes.Buffer
	if err := png.Encode(&file, whole); err != nil {
		t.Fatal(err)
	}
	all := parts(t, pictures, append(bytes.Clone(raw), file.Bytes()...))
	if len(all) != 4 {
		t.Fatal(len(all), "parts")
	}
	deep, err := png.Decode(bytes.NewReader(all[0]))
	if err != nil {
		t.Fatal(err)
	}
	if got, ok := deep.(*pixels.NRGBA64); !ok || !bytes.Equal(got.Pix, whole.Pix) {
		t.Errorf("another deep picture, %T", deep)
	}
	gray, err := png.Decode(bytes.NewReader(all[1]))
	if err != nil {
		t.Fatal(err)
	}
	if got, ok := gray.(*pixels.Gray); !ok || !bytes.Equal(got.Pix, shade) {
		t.Errorf("another gray picture, %T", gray)
	}
	near, err := jpeg.Decode(bytes.NewReader(all[2]))
	if err != nil {
		t.Fatal(err)
	}
	if _, ok := near.(*pixels.Gray); !ok || near.Bounds() != whole.Rect {
		t.Fatalf("%T of %v", near, near.Bounds())
	}
	for i, n := range shade {
		if got := near.At(i%wide, i/wide).(color.Gray).Y; int(got) < int(n)-24 || int(got) > int(n)+24 {
			t.Fatalf("pixel %d has %d, not about %d", i, got, n)
		}
	}
	if !bytes.Equal(all[3], whole.Pix) {
		t.Error("it reads another deep picture than Go wrote")
	}
}

const sortedFloats = `use std::encoding::binary
use std::slices

impl f(s: bytes) -> bytes:
    mut xs: List[f64] = []
    for i in range(len(s) // 8):
        xs.push(f64.ofBits(binary.readLittle64(s, 8 * i)))
    slices.sort(mut xs)
    mut out: bytes = []
    for i in range(len(xs)):
        n = f64.bits(xs[i])
        for k in range(8):
            b: u8 = (n >> 8 * k) & 0xff
            out.push(b)
    return out
`

func TestFloatsHaveOneOrder(t *testing.T) {
	t.Parallel()
	r := mathrand.New(mathrand.NewSource(7))
	all := []float64{0, math.Copysign(0, -1), math.Inf(1), math.Inf(-1), 5e-324, -5e-324, 1, 1}
	for range 500 {
		all = append(all, r.NormFloat64(), math.Ldexp(r.Float64()-0.5, r.Intn(2000)-1000))
	}
	bits := func(xs []float64) (b []byte) {
		for _, x := range xs {
			b = binary.LittleEndian.AppendUint64(b, math.Float64bits(x))
		}
		return b
	}
	data := bits(append(all, math.NaN()))
	slices.SortFunc(all, func(a, b float64) int {
		if a == b {
			return cmp.Compare(math.Copysign(1, a), math.Copysign(1, b))
		}
		return cmp.Compare(a, b)
	})
	alike(t, sortedFloats, data, bits(append(all, math.NaN())))
}

const shortFloats = `use std::encoding::binary
use std::math

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    for i in range(len(s) // 8):
        n = math.float32Bits(f64.ofBits(binary.readLittle64(s, 8 * i)))
        for k in range(4):
            b: u8 = (n >> 8 * k) & 0xff
            out.push(b)
    return out
`

func TestShortFloatsAreThoseOfGo(t *testing.T) {
	t.Parallel()
	all := []float64{0, math.Inf(1), math.MaxFloat64, 5e-324, math.MaxFloat32, 1, 0.1}
	add := func(x float64) { // and its neighbors
		all = append(all, x, math.Nextafter(x, math.Inf(1)), math.Nextafter(x, 0))
	}
	r := mathrand.New(mathrand.NewSource(8))
	for i := range 4000 {
		n := r.Uint32() & 0x7fffffff
		if i%4 == 0 {
			n &= 0x7fffff // below the least normal one
		}
		x, next := float64(math.Float32frombits(n)), float64(math.Float32frombits(n+1))
		if n >= 0x7f7fffff {
			continue
		}
		add(x)
		add((x + next) / 2)
		all = append(all, math.Float64frombits(r.Uint64()&math.MaxInt64))
	}
	add(math.Ldexp(1, -149))
	add(math.Ldexp(1, -150))
	add(math.Ldexp(1, -126))
	add(math.MaxFloat32 + math.Ldexp(1, 103)) // halfway to what has no place
	var data, want []byte
	for _, x := range all {
		if math.IsNaN(x) {
			continue
		}
		for _, x := range []float64{x, -x} {
			data = binary.LittleEndian.AppendUint64(data, math.Float64bits(x))
			want = binary.LittleEndian.AppendUint32(want, math.Float32bits(float32(x)))
		}
	}
	data = binary.LittleEndian.AppendUint64(data, math.Float64bits(math.NaN()))
	want = binary.LittleEndian.AppendUint32(want, math.Float32bits(float32(math.NaN())))
	alike(t, shortFloats, data, want)
}
