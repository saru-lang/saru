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
    int.appendTo(mut out, i)`, func(s []byte) string {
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
    int.appendTo(mut out, i + n)`, func(s []byte) string {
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
    int.appendTo(mut out, at + 1)`, func(s []byte) string { return fmt.Sprint(bytes.IndexByte(s, ',') + 1) }},
	{"step", "scan", `
    mut step = 2
    if len(s) > 9:
        out.push('0')
        step = 1
    else:
        step = 1
    mut i = 0
    while i < len(s) and s[i] != ',':
        decreases len(s) - i
        i += step
    int.appendTo(mut out, i)`, func(s []byte) string {
		i := bytes.IndexByte(s, ',')
		if i < 0 {
			i = len(s)
		}
		if len(s) > 9 {
			return "0" + fmt.Sprint(i)
		}
		return fmt.Sprint(i)
	}},
	{"run", "scan", `
    if len(s) > 0:
        mut k = 1
        while k < len(s) and k < 255 and s[k] == s[0]:
            decreases len(s) - k
            k += 1
        int.appendTo(mut out, k)`, func(s []byte) string {
		k := 1
		for k < len(s) && k < 255 && s[k] == s[0] {
			k++
		}
		if len(s) == 0 {
			return ""
		}
		return fmt.Sprint(k)
	}},
	// A byte of the second half is there only if the one of the first is no comma, as far as
	// the compiler knows, so the loop stays as it is.
	{"halves", "", `
    n = len(s) // 2
    mut i = 0
    while i < n and s[i] != ',' and s[n + i] == s[i]:
        decreases len(s) - i
        i += 1
    int.appendTo(mut out, i)`, func(s []byte) string {
		i, n := 0, len(s)/2
		for i < n && s[i] != ',' && s[n+i] == s[i] {
			i++
		}
		return fmt.Sprint(i)
	}},
	{"pair", "scan", `
    mut i = 0
    while i + 1 < len(s) and s[i] != ',' and s[i + 1] != 'c':
        decreases len(s) - i
        i += 1
    int.appendTo(mut out, i)`, func(s []byte) string {
		i := 0
		for i+1 < len(s) && s[i] != ',' && s[i+1] != 'c' {
			i++
		}
		return fmt.Sprint(i)
	}},
	// The limit of one part is none of the loop.
	{"part", "scan", `
    n = len(s) // 3
    mut i = 0
    while i < len(s) and (s[i] >= 'b' or i < n and s[i] == 'a'):
        decreases len(s) - i
        i += 1
    int.appendTo(mut out, i)`, func(s []byte) string {
		i := 0
		for i < len(s) && (s[i] >= 'b' || i < len(s)/3 && s[i] == 'a') {
			i++
		}
		return fmt.Sprint(i)
	}},
	// So far that the distance does not fit in a word, on either side.
	{"farthest", "scan", `
    most = 9223372036854775807 - len(s) // 1000000
    mut i = -5
    while i < most and i + 5 < len(s) and s[i + 5] != ',':
        decreases len(s) - i
        i += 1
    int.appendTo(mut out, i + 5)`, func(s []byte) string {
		if i := bytes.IndexByte(s, ','); i >= 0 {
			return fmt.Sprint(i)
		}
		return fmt.Sprint(len(s))
	}},
	{"lowest", "scan", `
    least = -9223372036854775807 + len(s) // 1000000
    mut i = 0
    while i < len(s) and (s[i] == 'a' or i + 2 < least and s[i] == 'b'):
        decreases len(s) - i
        i += 1
    int.appendTo(mut out, i)`, func(s []byte) string {
		i := 0
		for i < len(s) && s[i] == 'a' {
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
    int.appendTo(mut out, sum)`, func(s []byte) string { return fmt.Sprint(1234567 * len(s) * (len(s) + 1) / 2) }},
	{"sums", "fold", `
    mut a = 5
    mut b = 9
    for i in range(len(s)):
        x = s[i]
        a += x
        b += a
    int.appendTo(mut out, a)
    out.push(' ')
    int.appendTo(mut out, b)`, func(s []byte) string {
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
            int.appendTo(mut out, i - from)
            out.push(' ')
            from = i + 1
            n += 1
        else:
            if s[i] == 'c':
                n += i
    int.appendTo(mut out, n + from)`, func(s []byte) string {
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
    int.appendTo(mut out, sum + last)`, func(s []byte) string {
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
            int.appendTo(mut out, n)
            out.push(' ')
        i = end
        left = end
    int.appendTo(mut out, left)`, func(s []byte) string {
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
    int.appendTo(mut out, n)`, func(s []byte) string {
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
    int.appendTo(mut out, h)`, func(s []byte) string {
		h := 0
		for i, x := range s {
			h = (h*31 + (int(x)-100)*0x1234567*(i-7) - (i << 33) + 5 + (1 << 52)) % 1000003
		}
		return fmt.Sprint(h)
	}},
	{"cells", "map", `
    mut xs: List[f64] = []
    for i in range(len(s)):
        xs.push(f64(s[i]))
    for j in range(5):
        for i in range(len(xs)):
            xs[i] = xs[i] + 1.0 / f64((i + j) * (i + j + 1) // 2 + i + 1)
    mut h: u64 = 0
    for i in range(len(xs)):
        h = (h * 31 + f64.bits(xs[i])) % 0x10000000000000000
    int.appendTo(mut out, h >> 1)`, func(s []byte) string {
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
    int.appendTo(mut out, h)`, func(s []byte) string {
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
        int.appendTo(mut out, xs[i])`, func(s []byte) string {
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
    mut ys: List[f64] = []
    for i in range(41):
        ys.push(f64((len(s) + i * i) % 17))
    mut xs: List[f64] = []
    for _ in range(8 * 32):
        xs.push(1.0)
    for i in range(8):
        for k in range(9):
            for j in range(32):
                xs[i * 32 + j] = xs[i * 32 + j] / 3.0 + f64(i + k) * ys[k + j]
    mut h: u64 = 0
    for i in range(len(xs)):
        h = (h * 31 + f64.bits(xs[i])) % 0x10000000000000000
    int.appendTo(mut out, h >> 1)`, func(s []byte) string {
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

// Where only a proof says that a loop stops ahead of its end, or that a list is long enough
// where the loop comes to it, nothing is read that the loop would not come to but what lies
// in one page with a byte that it reads.
func TestLoopsReadWhatIsThere(t *testing.T) {
	t.Parallel()
	// A list of 1 MB ends where its memory does.
	list := `
    mut xs: bytes = []
    xs.reserve(1048576)
    for _ in range(1048575):
        xs.push(1)
    xs.push(7)`
	for _, c := range []struct{ name, code string }{
		{"a guard ahead of an empty list", `
fn look(xs: bytes, ys: bytes) -> int:
    for i in range(len(xs)):
        if xs[i] == 65:
            return 100 + i
        if ys[i] == 66:
            return 3
    return 4

impl f(n: int) -> int:
    return look("Abc", [])`},
		{"an end behind the list", `
fn look(xs: bytes, most: int) -> int:
    for i in range(3, most):
        if xs[i] == 7:
            return i - 1048475
    return 1

impl f(n: int) -> int:` + list + `
    return look(xs, len(xs) + n)`},
		{"a round that does something and ends the loop", `
fn look(xs: bytes, most: int) -> int:
    mut seen: List[int] = []
    for i in range(3, most):
        if xs[i] == 7 or xs[i] == 9:
            seen.push(i)
            if xs[i] == 7:
                return seen[0] - 1048475
    return 1

impl f(n: int) -> int:` + list + `
    return look(xs, len(xs) + n)`},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"a.sa": c.code + "\n", "spec.sa": "fn f(n: int) -> int:\n    return n\n"}
			prog, d := frontend.Load(&frontend.Package{Files: files, Shown: true}, std.Module)
			if d != nil {
				t.Fatal(d)
			}
			for _, tidy := range []bool{false, true} {
				code, err := executable(prog, prog.Fn("f"), native.Options{CheckMemory: tidy, Target: tested(t)})
				if err != nil {
					t.Fatal(err)
				}
				exe := filepath.Join(t.TempDir(), "f")
				if err := writeProgram(exe, code); err != nil {
					t.Fatal(err)
				}
				if out, err := exec.Command(exe, "100").CombinedOutput(); err != nil || strings.TrimSpace(string(out)) != "100" {
					t.Errorf("got %q, %v", out, err)
				}
			}
		})
	}
}

func TestWideLoops(t *testing.T) {
	t.Parallel()
	target := tested(t)
	impl, spec := "", ""
	for _, l := range loops {
		impl += "impl " + l.name + "(s: bytes) -> bytes:\n    mut out: bytes = []" + l.code + "\n    return out\n"
		spec += "fn " + l.name + "(s: bytes) -> bytes:\n    return s\n"
	}
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"loops.sa": impl, "spec.sa": spec}, Shown: true}, std.Module)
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
			if l.op == "" && strings.Contains(list, "= scan ") || l.op != "" && !strings.Contains(list, "= "+l.op+" ") {
				t.Errorf("the loop does not become a %q:\n%s", l.op, list)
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
					out, err := exec.Command(exe, path).Output() // not as input, behind which there is more memory
					if want := l.want(in); err != nil || string(out) != want {
						t.Fatalf("%d bytes of kind %d: %v, got %.200q, want %.200q", n, kind, err, out, want)
					}
				}
			}
		})
	}
}
