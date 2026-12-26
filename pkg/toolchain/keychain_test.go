package toolchain

import (
	"encoding/binary"
	"encoding/pem"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

const keychains = `use std::internal::keychain

impl main(s: bytes) -> bytes:
    mut out: bytes = []
    found = keychain.certificates(s)
    for i in range(len(found)):
        out.append(found[i])
    return out
`

func TestKeychains(t *testing.T) {
	t.Parallel()
	// Only the library itself can use the module.
	files := map[string]string{"a.sa": keychains, "spec.sa": "fn main(s: bytes) -> bytes:\n    ensure true\n"}
	prog, d := frontend.Load(&frontend.Package{Std: true, Path: "std/odd", Files: files}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("main"), native.Options{CheckMemory: true, Target: tested(t)})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "main")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	gives := func(data, want []byte) {
		t.Helper()
		file := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(file, data, 0o644); err != nil {
			t.Fatal(err)
		}
		if out, err := output(t, exe, file); err != nil || strings.TrimSuffix(out, "\n") != string(want) {
			t.Errorf("got %d bytes, %.40q, and wanted %d, %.40q; %v", len(out), out, len(want), want, err)
		}
	}
	be := binary.BigEndian.AppendUint32
	record := func(cert string) []byte {
		b := be(be(be(be(be(nil, uint32(60+len(cert))), 1), 0), 0), uint32(len(cert)))
		return append(append(b, make([]byte, 40)...), cert...)
	}
	table := func(kind uint32, slots ...string) []byte {
		b := be(be(be(be(be(be(be(nil, 0), kind), 2), 0), 0), 0), uint32(len(slots)))
		at := 28 + 4*len(slots)
		var records []byte
		for _, s := range slots {
			if s == "" { // a free place
				b = be(b, 4097)
				continue
			}
			b = be(b, uint32(at+len(records)))
			records = append(records, record(s)...)
		}
		return append(b, records...)
	}
	other, certs := table(1, "nothing."), table(0x80001000, "one cert", "", "and another.")
	file := be(be(be(be([]byte("kych"), 0x10000), 16), 20), 0)
	file = be(be(be(be(file, 0), 2), 16), uint32(16+len(other)))
	file = append(append(file, other...), certs...)
	gives(file, []byte("one certand another."))
	gives(file[:len(file)-1], []byte("one cert"))
	gives(file[4:], nil)
	broken := slices.Clone(file)
	for i := 4; i < len(broken); i++ {
		broken[i] = 0xff
	}
	gives(broken, nil)

	if tested(t) != MacOS {
		return
	}
	const system = "/System/Library/Keychains/SystemRootCertificates.keychain"
	kept, err := os.ReadFile(system)
	if err != nil {
		t.Fatal(err)
	}
	listed, err := exec.Command("security", "find-certificate", "-a", "-p", system).Output()
	if err != nil {
		t.Fatal(err)
	}
	var want []byte
	for b, rest := pem.Decode(listed); b != nil; b, rest = pem.Decode(rest) {
		want = append(want, b.Bytes...)
	}
	gives(kept, want)
}
