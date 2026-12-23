package toolchain

import (
	"bytes"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/saltbo/attest/pkg/arm64"
	"github.com/saltbo/attest/pkg/frontend"
	"github.com/saltbo/attest/pkg/macho"
	"github.com/saltbo/attest/std"
)

// Loops that are run many rounds at a time, each with the same in Go.
var loops = []struct {
	name, op, code string
	want           func(s []byte) string
}{
	{"quote", "scan", `
    let mut i = 0
    while i < len(s) and s[i] != '"' and s[i] != '\\' and s[i] >= 32 decreases len(s) - i { i += 1 }
    text.append_int(mut out, i)`, func(s []byte) string {
		i := 0
		for i < len(s) && s[i] != '"' && s[i] != '\\' && s[i] >= 32 {
			i++
		}
		return fmt.Sprint(i)
	}},
	{"letters", "scan", `
    let mut i = 0
    let mut n = 7
    while i < len(s) and (s[i] >= 'a' and s[i] <= 'z' or s[i] >= 'A' and s[i] <= 'Z') decreases len(s) - i {
        i += 1
        n += 3
    }
    text.append_int(mut out, i + n)`, func(s []byte) string {
		i := 0
		for i < len(s) && (s[i] >= 'a' && s[i] <= 'z' || s[i] >= 'A' && s[i] <= 'Z') {
			i++
		}
		return fmt.Sprint(4*i + 7)
	}},
	{"find", "scan", `
    let mut at = -1
    for i in range(len(s)) {
        if s[i] == ',' {
            at = i
            break
        }
    }
    text.append_int(mut out, at + 1)`, func(s []byte) string { return fmt.Sprint(bytes.IndexByte(s, ',') + 1) }},
	{"run", "scan", `
    if len(s) > 0 {
        let mut k = 1
        while k < len(s) and k < 255 and s[k] == s[0] decreases len(s) - k { k += 1 }
        text.append_int(mut out, k)
    }`, func(s []byte) string {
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
    let n = len(s) // 2
    let mut i = 0
    while i < n and s[i] != ',' and s[n + i] == s[i] decreases len(s) - i { i += 1 }
    text.append_int(mut out, i)`, func(s []byte) string {
		i, n := 0, len(s)/2
		for i < n && s[i] != ',' && s[n+i] == s[i] {
			i++
		}
		return fmt.Sprint(i)
	}},
	{"lower", "map", `
    out.push('>')
    for i in range(len(s)) {
        let c = s[i]
        if c >= 'A' and c <= 'Z' { out.push(c + 32) } else { out.push(c) }
    }`, func(s []byte) string {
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
    let n = len(s) // 2
    for i in range(n) { out.push((s[i] + s[n + i]) % 256) }
    out.push('.')`, func(s []byte) string {
		var out []byte
		for i := range len(s) / 2 {
			out = append(out, s[i]+s[len(s)/2+i])
		}
		return string(out) + "."
	}},
	{"fill", "fill", `
    let mut i = 0
    while i + 1 < len(s) decreases len(s) - i {
        let v = s[i + 1]
        for j in range(s[i]) { out.push(v) }
        i += 2
    }`, func(s []byte) string {
		var out []byte
		for i := 0; i+1 < len(s); i += 2 {
			out = append(out, bytes.Repeat(s[i+1:i+2], int(s[i]))...)
		}
		return string(out)
	}},
	{"numbers", "fill", `
    let mut ns: [i64] = []
    for i in range(len(s)) { ns.push(1234567) }
    let mut sum = 0
    for i in range(len(ns)) { sum += ns[i] * (i + 1) }
    text.append_int(mut out, sum)`, func(s []byte) string { return fmt.Sprint(1234567 * len(s) * (len(s) + 1) / 2) }},
	{"sums", "fold", `
    let mut a = 5
    let mut b = 9
    for i in range(len(s)) {
        let x = s[i]
        a += x
        b += a
    }
    text.append_int(mut out, a)
    out.push(' ')
    text.append_int(mut out, b)`, func(s []byte) string {
		a, b := 5, 9
		for _, x := range s {
			a += int(x)
			b += a
		}
		return fmt.Sprint(a, b)
	}},
	{"commas", "mask", `
    let mut from = 0
    let mut n = 0
    for i in range(len(s)) {
        if s[i] == ',' {
            text.append_int(mut out, i - from)
            out.push(' ')
            from = i + 1
            n += 1
        } else {
            if s[i] == 'c' { n += i }
        }
    }
    text.append_int(mut out, n + from)`, func(s []byte) string {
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
    let mut last = 0
    let mut sum = 0
    for i in range(1, len(s)) {
        if s[i] != s[i - 1] {
            if i == 40000 { break }
            out.push(s[i - 1])
            sum += (i - last) * i
            last = i
        }
    }
    text.append_int(mut out, sum + last)`, func(s []byte) string {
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
    let mut i = 0
    let mut left = len(s)
    while i < len(s) and i < 100 decreases len(s) - i {
        let end = i + 1 + s[i] % 18
        if end <= len(s) {
            let mut n = 0
            for k in range(i, end) { n = n * 10 + (s[k] - '0') }
            text.append_int(mut out, n)
            out.push(' ')
        }
        i = end
        left = end
    }
    text.append_int(mut out, left)`, func(s []byte) string {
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
    let mut n = 0
    for i in range(len(s)) {
        if s[i] == ',' or s[i] > 200 { n += 1 }
    }
    text.append_int(mut out, n)`, func(s []byte) string {
		n := 0
		for _, x := range s {
			if x == ',' || x > 200 {
				n++
			}
		}
		return fmt.Sprint(n)
	}},
}

func TestWideLoops(t *testing.T) {
	if runtime.GOOS != "darwin" || runtime.GOARCH != "arm64" {
		t.Skip("the only target is macOS on ARM64")
	}
	impl, spec := "use std.text\n", ""
	for _, l := range loops {
		impl += "fn " + l.name + "(s: bytes) -> bytes\n    implements " + l.name + "\n{\n    let mut out: bytes = []" + l.code + "\n    return out\n}\n"
		spec += "spec " + l.name + "(s: bytes) -> bytes:\n    return s\n"
	}
	prog, d := frontend.Load(map[string]string{"loops.impl": impl, "loops.spec": spec}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	for _, l := range loops {
		t.Run(l.name, func(t *testing.T) {
			t.Parallel()
			list, err := arm64.Listing(prog, prog.Fn(l.name))
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(list, "= "+l.op+" ") {
				t.Errorf("the loop does not become a %s:\n%s", l.op, list)
			}
			code, err := arm64.Program(prog, prog.Fn(l.name), true)
			if err != nil {
				t.Fatal(err)
			}
			dir := t.TempDir()
			exe := filepath.Join(dir, l.name)
			if err := os.WriteFile(exe, macho.Executable(code), 0o755); err != nil {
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
