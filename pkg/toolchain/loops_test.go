package toolchain

import (
	"bytes"
	"fmt"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// Loops that are run many rounds at a time, each with the same in Go.
var loops = []struct {
	name, op, code string
	want           func(s []byte) string
}{
	{"quote", "scan", `
    mut i = 0
    while i < len(s) and s[i] != '"' and s[i] != '\\' and s[i] >= 32:
        decreases len(s) - i
        i += 1
    strconv.appendInt(mut out, i)`, func(s []byte) string {
		i := 0
		for i < len(s) && s[i] != '"' && s[i] != '\\' && s[i] >= 32 {
			i++
		}
		return fmt.Sprint(i)
	}},
	{"letters", "scan", `
    mut i = 0
    mut n = 7
    while i < len(s) and (s[i] >= 'a' and s[i] <= 'z' or s[i] >= 'A' and s[i] <= 'Z'):
        decreases len(s) - i
        i += 1
        n += 3
    strconv.appendInt(mut out, i + n)`, func(s []byte) string {
		i := 0
		for i < len(s) && (s[i] >= 'a' && s[i] <= 'z' || s[i] >= 'A' && s[i] <= 'Z') {
			i++
		}
		return fmt.Sprint(4*i + 7)
	}},
	{"find", "scan", `
    mut at = -1
    for i in range(len(s)):
        if s[i] == ',':
            at = i
            break
    strconv.appendInt(mut out, at + 1)`, func(s []byte) string { return fmt.Sprint(bytes.IndexByte(s, ',') + 1) }},
	{"run", "scan", `
    if len(s) > 0:
        mut k = 1
        while k < len(s) and k < 255 and s[k] == s[0]:
            decreases len(s) - k
            k += 1
        strconv.appendInt(mut out, k)`, func(s []byte) string {
		k := 1
		for k < len(s) && k < 255 && s[k] == s[0] {
			k++
		}
		if len(s) == 0 {
			return ""
		}
		return fmt.Sprint(k)
	}},
	{"halves", "scan", `
    n = len(s) // 2
    mut i = 0
    while i < n and s[i] != ',' and s[n + i] == s[i]:
        decreases len(s) - i
        i += 1
    strconv.appendInt(mut out, i)`, func(s []byte) string {
		i, n := 0, len(s)/2
		for i < n && s[i] != ',' && s[n+i] == s[i] {
			i++
		}
		return fmt.Sprint(i)
	}},
	{"lower", "map", `
    out.push('>')
    for i in range(len(s)):
        c = s[i]
        if c >= 'A' and c <= 'Z':
            out.push(c + 32)
        else:
            out.push(c)`, func(s []byte) string {
		out := []byte(">")
		for _, c := range s {
			if c >= 'A' && c <= 'Z' {
				c += 32
			}
			out = append(out, c)
		}
		return string(out)
	}},
	{"mix", "map", `
    n = len(s) // 2
    for i in range(n):
        out.push((s[i] + s[n + i]) % 256)
    out.push('.')`, func(s []byte) string {
		var out []byte
		for i := range len(s) / 2 {
			out = append(out, s[i]+s[len(s)/2+i])
		}
		return string(out) + "."
	}},
	{"fill", "fill", `
    mut i = 0
    while i + 1 < len(s):
        decreases len(s) - i
        v = s[i + 1]
        for _ in range(s[i]):
            out.push(v)
        i += 2`, func(s []byte) string {
		var out []byte
		for i := 0; i+1 < len(s); i += 2 {
			out = append(out, bytes.Repeat(s[i+1:i+2], int(s[i]))...)
		}
		return string(out)
	}},
	{"numbers", "fill", `
    mut ns: List[int] = []
    for _ in range(len(s)):
        ns.push(1234567)
    mut sum = 0
    for i in range(len(ns)):
        sum += ns[i] * (i + 1)
    strconv.appendInt(mut out, sum)`, func(s []byte) string { return fmt.Sprint(1234567 * len(s) * (len(s) + 1) / 2) }},
	{"sums", "fold", `
    mut a = 5
    mut b = 9
    for i in range(len(s)):
        x = s[i]
        a += x
        b += a
    strconv.appendInt(mut out, a)
    out.push(' ')
    strconv.appendInt(mut out, b)`, func(s []byte) string {
		a, b := 5, 9
		for _, x := range s {
			a += int(x)
			b += a
		}
		return fmt.Sprint(a, b)
	}},
	{"commas", "mask", `
    mut from = 0
    mut n = 0
    for i in range(len(s)):
        if s[i] == ',':
            strconv.appendInt(mut out, i - from)
            out.push(' ')
            from = i + 1
            n += 1
        else:
            if s[i] == 'c':
                n += i
    strconv.appendInt(mut out, n + from)`, func(s []byte) string {
		var out strings.Builder
		from, n := 0, 0
		for i, c := range s {
			if c == ',' {
				fmt.Fprint(&out, i-from, " ")
				from = i + 1
				n++
			} else if c == 'c' {
				n += i
			}
		}
		fmt.Fprint(&out, n+from)
		return out.String()
	}},
	{"changes", "mask", `
    mut last = 0
    mut sum = 0
    for i in range(1, len(s)):
        if s[i] != s[i - 1]:
            if i == 40000:
                break
            out.push(s[i - 1])
            sum += (i - last) * i
            last = i
    strconv.appendInt(mut out, sum + last)`, func(s []byte) string {
		var out []byte
		last, sum := 0, 0
		for i := 1; i < len(s); i++ {
			if s[i] != s[i-1] {
				if i == 40000 {
					break
				}
				out = append(out, s[i-1])
				sum += (i - last) * i
				last = i
			}
		}
		return string(out) + fmt.Sprint(sum+last)
	}},
	{"number", "decimal", `
    mut i = 0
    mut left = len(s)
    while i < len(s) and i < 100:
        decreases len(s) - i
        end = i + 1 + s[i] % 18
        if end <= len(s):
            mut n = 0
            for k in range(i, end):
                n = n * 10 + (s[k] - '0')
            strconv.appendInt(mut out, n)
            out.push(' ')
        i = end
        left = end
    strconv.appendInt(mut out, left)`, func(s []byte) string {
		var out strings.Builder
		i, left := 0, len(s)
		for i < len(s) && i < 100 {
			end := i + 1 + int(s[i]%18)
			if end <= len(s) {
				n := 0
				for k := i; k < end; k++ {
					n = n*10 + int(s[k]) - '0'
				}
				fmt.Fprint(&out, n, " ")
			}
			i, left = end, end
		}
		fmt.Fprint(&out, left)
		return out.String()
	}},
	{"count", "fold", `
    mut n = 0
    for i in range(len(s)):
        if s[i] == ',' or s[i] > 200:
            n += 1
    strconv.appendInt(mut out, n)`, func(s []byte) string {
		n := 0
		for _, x := range s {
			if x == ',' || x > 200 {
				n++
			}
		}
		return fmt.Sprint(n)
	}},
	{"rounds", "map", `
    mut xs: List[int] = []
    for i in range(len(s)):
        xs.push((s[i] - 100) * 0x1234567)
    for i in range(len(xs)):
        xs[i] = xs[i] * (i - 7) - (i << 33) + 5
    mut h = 0
    for i in range(len(xs)):
        h = (h * 31 + xs[i] + 0x10000000000000) % 1000003
    strconv.appendInt(mut out, h)`, func(s []byte) string {
		h := 0
		for i, x := range s {
			h = (h*31 + (int(x)-100)*0x1234567*(i-7) - (i << 33) + 5 + (1 << 52)) % 1000003
		}
		return fmt.Sprint(h)
	}},
	{"cells", "map", `
    mut xs: List[float] = []
    for i in range(len(s)):
        xs.push(float(s[i]))
    for j in range(5):
        for i in range(len(xs)):
            xs[i] = xs[i] + 1.0 / float((i + j) * (i + j + 1) // 2 + i + 1)
    mut h: u64 = 0
    for i in range(len(xs)):
        h = (h * 31 + float.bits(xs[i])) % 0x10000000000000000
    strconv.appendInt(mut out, h >> 1)`, func(s []byte) string {
		var h uint64
		for i, c := range s {
			x := float64(c)
			for j := range 5 {
				x += 1 / float64((i+j)*(i+j+1)/2+i+1)
			}
			h = h*31 + math.Float64bits(x)
		}
		return fmt.Sprint(h >> 1)
	}},
	{"equals", "map", `
    mut xs: List[int] = []
    for i in range(len(s)):
        xs.push(s[i] % 5 + (i % 2 << 40))
    for i in range(len(xs)):
        x = xs[i]
        xs[i] = 7 if x == 3 and i != 4 else x
    mut h = 0
    for i in range(len(xs)):
        h = (h * 31 + xs[i]) % 1000003
    strconv.appendInt(mut out, h)`, func(s []byte) string {
		h := 0
		for i, c := range s {
			x := int(c)%5 + i%2<<40
			if x == 3 && i != 4 {
				x = 7
			}
			h = (h*31 + x) % 1000003
		}
		return fmt.Sprint(h)
	}},
	{"steps", "store", `
    mut xs: List[int] = []
    for i in range(6):
        xs.push(i + 1)
    for k in range(len(s)):
        for i in range(5):
            for j in range(i + 1, 6):
                d = xs[i] + xs[j] * s[k]
                xs[i] = (xs[i] * 3 + d) % 1000003
                if d % 2 == 0:
                    xs[j] = (xs[j] + d * i) % 1000003
    for i in range(6):
        strconv.appendInt(mut out, xs[i])`, func(s []byte) string {
		xs := []int{1, 2, 3, 4, 5, 6}
		for _, c := range s {
			for i := range 5 {
				for j := i + 1; j < 6; j++ {
					d := xs[i] + xs[j]*int(c)
					xs[i] = (xs[i]*3 + d) % 1000003
					if d%2 == 0 {
						xs[j] = (xs[j] + d*i) % 1000003
					}
				}
			}
		}
		out := ""
		for _, x := range xs {
			out += fmt.Sprint(x)
		}
		return out
	}},
	{"tiles", "map", `
    mut ys: List[float] = []
    for i in range(41):
        ys.push(float((len(s) + i * i) % 17))
    mut xs: List[float] = []
    for _ in range(8 * 32):
        xs.push(1.0)
    for i in range(8):
        for k in range(9):
            for j in range(32):
                xs[i * 32 + j] = xs[i * 32 + j] / 3.0 + float(i + k) * ys[k + j]
    mut h: u64 = 0
    for i in range(len(xs)):
        h = (h * 31 + float.bits(xs[i])) % 0x10000000000000000
    strconv.appendInt(mut out, h >> 1)`, func(s []byte) string {
		var h uint64
		for i := range 8 {
			for j := range 32 {
				x := 1.0
				for k := range 9 {
					x = x/3 + float64(float64(i+k)*float64((len(s)+(k+j)*(k+j))%17))
				}
				h = h*31 + math.Float64bits(x)
			}
		}
		return fmt.Sprint(h >> 1)
	}},
}

func TestWideLoops(t *testing.T) {
	t.Parallel()
	target := tested(t)
	impl, spec := "use std.strconv\n", ""
	for _, l := range loops {
		impl += "impl " + l.name + "(s: Bytes) -> Bytes:\n    mut out: Bytes = []" + l.code + "\n    return out\n"
		spec += "fn " + l.name + "(s: Bytes) -> Bytes:\n    return s\n"
	}
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"loops.sa": impl, "spec.sa": spec}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	for _, l := range loops {
		t.Run(l.name, func(t *testing.T) {
			t.Parallel()
			list, err := native.Listing(prog, prog.Fn(l.name), limits(target))
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(list, "= "+l.op+" ") {
				t.Errorf("the loop does not become a %s:\n%s", l.op, list)
			}
			code, err := executable(prog, prog.Fn(l.name), native.Options{CheckMemory: true, Target: target})
			if err != nil {
				t.Fatal(err)
			}
			dir := t.TempDir()
			exe := filepath.Join(dir, l.name)
			if err := writeProgram(exe, code); err != nil {
				t.Fatal(err)
			}
			r := rand.New(rand.NewSource(3))
			var sizes []int
			for n := range 40 {
				sizes = append(sizes, n)
			}
			// Files that end where a page of memory does, and long ones.
			for _, n := range []int{63, 64, 65, 200, 1000, 16383, 16384, 16385, 16384*2 - 5, 16384 * 2, 70000, 300001} {
				sizes = append(sizes, n)
			}
			for _, n := range sizes {
				for kind := range 3 {
					in := make([]byte, n)
					for i := range in {
						switch kind {
						case 0:
							in[i] = byte(r.Intn(256))
						case 1:
							in[i] = 255
						case 2:
							in[i] = "abcXYZ"[i%max(1, n/2)%6]
						}
					}
					if kind == 2 && n > 0 && r.Intn(2) == 0 {
						in[n-1-r.Intn(min(n, 20))] = ",\"\n"[r.Intn(3)]
					}
					path := filepath.Join(dir, "input")
					if err := os.WriteFile(path, in, 0o644); err != nil {
						t.Fatal(err)
					}
					f, err := os.Open(path)
					if err != nil {
						t.Fatal(err)
					}
					cmd := exec.Command(exe, "-")
					cmd.Stdin = f
					out, err := cmd.Output()
					f.Close()
					if want := l.want(in); err != nil || string(out) != want {
						t.Fatalf("%d bytes of kind %d: %v, got %.200q, want %.200q", n, kind, err, out, want)
					}
				}
			}
		})
	}
}
