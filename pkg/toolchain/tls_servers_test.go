package toolchain

import (
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// The servers with TLS of several tests are one program, because most of each is TLS and
// takes seconds to make. The first argument says which server it is.
const tlsServersSpec = `fn start(server: int, how: int, a: bytes, b: bytes, c: bytes, d: bytes) -> int:
    ensure true
fn safely(certificates: bytes, key: bytes, others: bytes, otherKey: bytes) -> int:
    ensure true
fn welcoming(asks: int, certificates: bytes, key: bytes, trusted: bytes) -> int:
    ensure true
fn renewed(chain: bytes, key: bytes, chain2: bytes, key2: bytes) -> int:
    ensure true
fn both(pieces: int, certificates: bytes, key: bytes) -> int:
    ensure true
`

const tlsServersStart = `impl start(server: int, how: int, a: bytes, b: bytes, c: bytes, d: bytes) -> int:
    if server == 0:
        return safely(a, b, c, d)
    if server == 1:
        return welcoming(how, a, b, c)
    if server == 2:
        return renewed(a, b, c, d)
    return both(how, a, b)
`

var tlsServers struct {
	once sync.Once
	exe  string
	err  error
}

// tlsServer gives the command that starts one of the servers. It takes up to four files.
func tlsServer(t *testing.T, name string, how int, files ...string) *exec.Cmd {
	t.Helper()
	target, s := tested(t), &tlsServers
	s.once.Do(func() {
		prog, d := frontend.Load(&frontend.Package{Files: map[string]string{
			"safely.sa": strings.Replace(site, "use std::net\n", "use std::crypto::tls\nuse std::net\n", 1) + safeSite + openFiles,
			"both.sa":   both, "renewed.sa": renewed, "welcoming.sa": welcoming, "start.sa": tlsServersStart, "spec.sa": siteSpec + tlsServersSpec,
		}, Std: true, Shown: true}, std.Module)
		if d != nil {
			s.err = d
			return
		}
		code, err := executable(prog, prog.Fn("start"), native.Options{CheckMemory: true, Target: target})
		if err != nil {
			s.err = err
			return
		}
		// This cache is only for the tests of this process, and goes with it.
		s.exe = filepath.Join(os.Getenv("SARU_CACHE"), "tls-servers")
		s.err = writeProgram(s.exe, code)
	})
	if s.err != nil {
		t.Fatal(s.err)
	}
	server := slices.Index([]string{"safely", "welcoming", "renewed", "both"}, name)
	if server < 0 {
		t.Fatal("there is no server ", name)
	}
	args := append([]string{strconv.Itoa(server), strconv.Itoa(how)}, files...)
	for len(args) < 6 {
		args = append(args, os.DevNull)
	}
	return exec.Command(s.exe, args...)
}
