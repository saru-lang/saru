package toolchain

import (
	"bufio"
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	crand "crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"encoding/pem"
	"fmt"
	"io"
	"math/rand/v2"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

const filer = `use std::crypto::tls
use std::errors
use std::fs
use std::net::http
use std::net::http::files
use std::net::http::routes
use std::net::http::stream
use std::time

# With a certificate it speaks HTTPS.
impl f(address: bytes, root: bytes, certificate: bytes, key: bytes) -> int:
    match move pages(root):
        case Ok(site):
            return served(address, site, certificate, key)
        case Err(_):
            return 2

# A guard stands ahead of a part of what the rest of the table gives to all.
fn pages(root: bytes) -> Result[routes.Table, errors.Problem]:
    open = try files.openDirectory(root)
    held = try files.openDirectory(f"{root}/private")
    fresh = try fs.openRoot(root)
    return Ok(routes.newTable([
        routes.below("/d", open),
        routes.below("/d/private", routes.LoginGuard("private", [http.Login("ann", "b")], held)),
        routes.below("/t", files.newTree(fs.Directory(root.clone()))),
        routes.below("/t/private", routes.LoginGuard("private", [http.Login("ann", "b")], files.newTree(fs.Directory(f"{root}/private")))),
        routes.get("/rest/{path...}", routes.Page(rest)),
        routes.below("/rest/private", routes.LoginGuard("private", [], routes.newWhole(routes.Page(rest)))),
        routes.below("/fresh", files.Directory(fresh, time.hour))
    ]))

fn rest(request: http.Request) -> http.Response:
    path = request.part("path")
    if path is None:
        return http.Response(500, http.Plain, [], "")
    return http.Response(200, http.Plain, [], path.value.clone())

fn served(address: bytes, move site: routes.Table, certificate: bytes, key: bytes) -> int:
    match tls.parseIdentity(certificate, key):
        case Some(id):
            return 0 if stream.serveTlsAt(address, tls.newConfig([id], []), site) is Ok else 1
        case None:
            return 0 if stream.serveAt(address, site) is Ok else 1
`

const filerSpec = "fn f(address: bytes, root: bytes, certificate: bytes, key: bytes) -> int:\n    ensure true\n"

// fileOf writes a file for a test and gives its name.
func fileOf(t *testing.T, data []byte) string {
	t.Helper()
	name := filepath.Join(t.TempDir(), "data")
	if err := os.WriteFile(name, data, 0o600); err != nil {
		t.Fatal(err)
	}
	return name
}

func TestFiles(t *testing.T) {
	above := t.TempDir()
	root := filepath.Join(above, "public")
	big := make([]byte, 3_000_000)
	r := rand.New(rand.NewPCG(5, 6))
	for i := range big {
		big[i] = byte(r.Uint32())
	}
	changed := time.Date(2026, 3, 4, 5, 6, 7, 890_000_000, time.UTC)
	for name, data := range map[string]string{
		"secret.txt": "secret", "public/index.html": "home", "public/css/a.css": "0123456789", "public/big.bin": string(big),
		"public/.env": "secret", "public/.git/config": "secret", "public/.well-known/a.txt": "known", "public/sub/x.txt": "x",
		"public/a b.txt": "blank", "public/picture": "\x89PNG\r\n\x1a\n", "public/page": "<html><script>", "public/docs/index.html": "docs", "public/empty.txt": "", "public/private/a.txt": "guarded",
	} {
		p := filepath.Join(above, name)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(data), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.Chtimes(p, changed, changed); err != nil {
			t.Fatal(err)
		}
	}
	for link, to := range map[string]string{"out.txt": "../secret.txt", "up": "..", "in.txt": "css/a.css"} {
		if err := os.Symlink(to, filepath.Join(root, link)); err != nil {
			t.Fatal(err)
		}
	}
	exe := program(t, filer, filerSpec, "f")
	place, none := fileOf(t, []byte(root)), fileOf(t, nil)
	t.Run("HTTP/2", func(t *testing.T) { filesOverTLS(t, exe, place, big) })
	address := started(t, exe, place, none, none)
	c, err := net.Dial("tcp", address)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(30 * time.Second))
	in := bufio.NewReader(c)
	ask := func(line, headers string) (*http.Response, string) {
		t.Helper()
		fmt.Fprintf(c, "%s HTTP/1.1\r\nHost: a\r\n%s\r\n", line, headers)
		method, _, _ := strings.Cut(line, " ")
		q, _ := http.NewRequest(method, "/", nil)
		a, err := http.ReadResponse(in, q)
		if err != nil {
			t.Fatal(line, err)
		}
		got, err := io.ReadAll(a.Body)
		if err != nil {
			t.Fatal(line, err)
		}
		return a, string(got)
	}
	for _, at := range []string{"/d", "/t"} {
		for _, x := range []struct {
			line, headers string
			status        int
			want, header  string
		}{
			{"GET /", "", 200, "home", "Content-Type: text/html; charset=utf-8"},
			{"GET /css/a.css", "", 200, "0123456789", "Content-Type: text/css; charset=utf-8"},
			{"GET /css/a.css?v=2", "", 200, "0123456789", "Content-Length: 10"},
			{"HEAD /css/a.css", "", 200, "", "Content-Length: 10"},
			{"GET /a%20b.txt", "", 200, "blank", "X-Content-Type-Options: nosniff"},
			{"GET /c%73s/a.css", "", 200, "0123456789", ""},
			{"GET /private/a.txt", "Authorization: Basic YW5uOmI=\r\n", 200, "guarded", ""},
			{"GET /private/a.txt", "", 401, "Unauthorized\n", ""},
			{"GET /priv%61te/a.txt", "", 401, "Unauthorized\n", ""},
			{"GET /%70%72ivate/%61.txt", "", 401, "Unauthorized\n", ""},
			{"GET /private//a.txt", "", 401, "Unauthorized\n", ""},
			{"GET /private/./a.txt", "", 401, "Unauthorized\n", ""},
			{"GET /private/../private/a.txt", "", 401, "Unauthorized\n", ""},
			{"GET /private/", "", 401, "Unauthorized\n", ""},
			{"GET /picture", "", 200, "\x89PNG\r\n\x1a\n", "Content-Type: image/png"},
			{"GET /page", "", 200, "<html><script>", "Content-Type: text/plain; charset=utf-8"},
			{"GET /empty.txt", "", 200, "", "Content-Length: 0"},
			{"GET /big.bin", "", 200, string(big), "Accept-Ranges: bytes"},
			{"GET /.well-known/a.txt", "", 200, "known", "Cache-Control: no-cache"},
			{"GET /docs/", "", 200, "docs", ""},
			{"GET /docs?a=b", "", 308, "", "Location: ./docs/?a=b"},
			{"GET /sub/", "", 404, "Not Found\n", ""},
			{"GET /missing", "", 404, "Not Found\n", ""},
			{"GET /css/a.css/", "", 404, "Not Found\n", ""},
			{"POST /css/a.css", "", 405, "Method Not Allowed\n", "Allow: GET, HEAD"},

			{"GET /css/a.css", "Range: bytes=2-4\r\n", 206, "234", "Content-Range: bytes 2-4/10"},
			{"GET /css/a.css", "Range: bytes=7-\r\n", 206, "789", "Content-Range: bytes 7-9/10"},
			{"GET /css/a.css", "Range: bytes=7-99\r\n", 206, "789", "Content-Range: bytes 7-9/10"},
			{"GET /css/a.css", "Range: bytes=-3\r\n", 206, "789", "Content-Range: bytes 7-9/10"},
			{"GET /css/a.css", "Range: bytes=-30\r\n", 206, "0123456789", "Content-Range: bytes 0-9/10"},
			{"GET /css/a.css", "Range: bytes=10-\r\n", 416, "", "Content-Range: bytes */10"},
			{"GET /css/a.css", "Range: bytes=-0\r\n", 416, "", "Content-Range: bytes */10"},
			{"GET /empty.txt", "Range: bytes=0-\r\n", 416, "", "Content-Range: bytes */0"},
			{"GET /css/a.css", "Range: bytes=4-2\r\n", 200, "0123456789", ""},
			{"GET /css/a.css", "Range: bytes=0-1,4-5\r\n", 200, "0123456789", ""},
			{"GET /css/a.css", "Range: lines=1-2\r\n", 200, "0123456789", ""},
			{"GET /css/a.css", "Range: bytes=99999999999999999999-\r\n", 200, "0123456789", ""},
			{"HEAD /css/a.css", "Range: bytes=2-4\r\n", 200, "", "Content-Length: 10"},
			{"GET /css/a.css", "Range: bytes=2-4\r\nIf-Range: \"other\"\r\n", 200, "0123456789", ""},
			{"GET /css/a.css", "Range: bytes=2-4\r\nIf-Range: Wed, 04 Mar 2026 05:06:07 GMT\r\n", 206, "234", ""},
			{"GET /css/a.css", "If-Match: \"other\"\r\n", 412, "", ""},
			{"GET /css/a.css", "If-Match: *\r\n", 200, "0123456789", "Last-Modified: Wed, 04 Mar 2026 05:06:07 GMT"},
			{"GET /css/a.css", "If-None-Match: *\r\n", 304, "", ""},
			{"GET /css/a.css", "If-Modified-Since: Wed, 04 Mar 2026 05:06:07 GMT\r\n", 304, "", ""},
			{"GET /css/a.css", "If-Modified-Since: Thu, 05 Mar 2026 05:06:07 GMT\r\n", 304, "", ""},
			{"GET /css/a.css", "If-Modified-Since: Wed, 04 Mar 2026 05:06:06 GMT\r\n", 200, "0123456789", ""},
			{"GET /css/a.css", "If-Modified-Since: yesterday\r\n", 200, "0123456789", ""},
			{"GET /css/a.css", "If-None-Match: \"other\"\r\nIf-Modified-Since: Thu, 05 Mar 2026 05:06:07 GMT\r\n", 200, "0123456789", ""},
		} {
			line := strings.Replace(x.line, " /", " "+at+"/", 1)
			a, got := ask(line, x.headers)
			if name, value, _ := strings.Cut(x.header, ": "); a.StatusCode != x.status || got != x.want || a.Header.Get(name) != value {
				t.Errorf("%s %s gave %d %.40q %v", line, x.headers, a.StatusCode, got, a.Header)
			}
		}
		// Every way that has led out of a directory somewhere.
		for _, path := range []string{
			"/../secret.txt", "/%2e%2e/secret.txt", "/%2E%2E%2Fsecret.txt", "/..%2fsecret.txt", "/sub/../../secret.txt", "/sub/..%2f..%2fsecret.txt",
			"/./index.html", "/sub/./x.txt", "/sub/../index.html", "//index.html", "/sub//x.txt", "/%2F" + strings.TrimPrefix(above, "/") + "/secret.txt",
			"/" + above + "/secret.txt", "/index.html%00", "/index.html%00.txt", "/%00", "/..", "/../", "/.", "/%2e", "/.env", "/.git/config", "/%2egit/config", "/sub/.%2e/.env",
			"/%252e%252e/secret.txt", `/..\secret.txt`, "/css%2Fa.css", "/css%2fa.css",
			// No other spelling of a path goes around the guard that stands on it.
			"/private%2Fa.txt", "/private%2fa.txt", "/%70rivate%2Fa.txt", "//private/a.txt", "/./private/a.txt", "/%2e/private/a.txt", "/%2E/private/a.txt",
			"/css/../private/a.txt", "/css/%2e%2E/private/a.txt", "/css/%2E%2e%2Fprivate/a.txt", "/%2Fprivate/a.txt", "/private%252Fa.txt", "/private%00/a.txt",
			`/private\a.txt`, "/private%5Ca.txt", "/private./a.txt", "/private%20/a.txt", "/private;/a.txt",
			"/" + strings.Repeat("a", 300), "/" + strings.Repeat("a/", 3000),
		} {
			if a, got := ask("GET "+at+path, ""); a.StatusCode != 404 {
				t.Errorf("%s%s gave %d %q", at, path, a.StatusCode, got)
			}
		}
		// What a client has is not sent again, however it is asked for.
		a, _ := ask("GET "+at+"/css/a.css", "")
		tag := a.Header.Get("ETag")
		for _, tags := range []string{tag, "W/" + tag, `"other", ` + tag} {
			if a, got := ask("GET "+at+"/css/a.css", "If-None-Match: "+tags+"\r\n"); a.StatusCode != 304 || got != "" || a.Header.Get("ETag") != tag {
				t.Errorf("%s: %s gave %d %q %v", at, tags, a.StatusCode, got, a.Header)
			}
		}
		if a, got := ask("GET "+at+"/css/a.css", "Range: bytes=0-0\r\nIf-Range: "+tag+"\r\n"); a.StatusCode != 206 || got != "0" {
			t.Errorf("%s: a part of the same file gave %d %q", at, a.StatusCode, got)
		}
	}
	// No link below the directory is followed, wherever it leads. An fs.Tree says itself what
	// it has.
	for _, path := range []string{"/out.txt", "/in.txt", "/up/secret.txt", "/up/public/index.html", "/up/"} {
		if a, got := ask("GET /d"+path, ""); a.StatusCode != 404 {
			t.Errorf("the link %s gave %d %q", path, a.StatusCode, got)
		}
	}
	// The value of a name for the rest says how the path was written: a "/" in it was one.
	for path, want := range map[string]int{
		"/rest/a/b": 200, "/rest/a%2Fb": 404, "/rest/private/a": 401, "/rest/private%2Fa": 404, "/rest/%70rivate/a": 401, "/rest/./private/a": 404, "/rest//private/a": 404, "/rest/b/../private/a": 404, "/rest/%2e%2E/a": 404, "/rest/a%00": 404, "/rest/a/": 200, "/rest/": 200,
	} {
		if a, got := ask("GET "+path, ""); a.StatusCode != want || want == 200 && got != strings.TrimPrefix(path, "/rest/") {
			t.Errorf("%s gave %d %q", path, a.StatusCode, got)
		}
	}
	if a, _ := ask("GET /fresh/css/a.css", ""); a.Header.Get("Cache-Control") != "max-age=3600" {
		t.Errorf("a file that stays fresh came with %v", a.Header)
	}
	// Another file has another tag.
	if err := os.WriteFile(filepath.Join(root, "css/a.css"), []byte("9876543210"), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, at := range []string{"/d", "/t"} {
		if a, got := ask("GET "+at+"/css/a.css", "If-Modified-Since: Wed, 04 Mar 2026 05:06:07 GMT\r\n"); a.StatusCode != 200 || got != "9876543210" {
			t.Errorf("%s: a changed file gave %d %q", at, a.StatusCode, got)
		}
	}
}

// filesOverTLS asks for files over HTTP/2, in which nothing but the headers says how long a
// file is.
func filesOverTLS(t *testing.T, exe, place string, big []byte) {
	certificate, key, pool := identityFiles(t)
	address := started(t, exe, place, certificate, key)
	client := &http.Client{Timeout: 20 * time.Second, Transport: &http.Transport{ForceAttemptHTTP2: true, TLSClientConfig: &tls.Config{RootCAs: pool, ServerName: "localhost"}}}
	defer client.CloseIdleConnections()
	for _, x := range []struct {
		method, headers string
		status          int
		length          int64
		want            []byte
	}{
		{"GET", "", 200, 3_000_000, big},
		{"HEAD", "", 200, 3_000_000, nil},
		{"GET", "bytes=100000-299999", 206, 200_000, big[100_000:300_000]},
		{"GET", "bytes=3000000-", 416, 0, nil},
	} {
		q, _ := http.NewRequest(x.method, "https://"+address+"/d/big.bin", nil)
		if x.headers != "" {
			q.Header.Set("Range", x.headers)
		}
		a, err := client.Do(q)
		if err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(a.Body)
		a.Body.Close()
		if err != nil || a.ProtoMajor != 2 || a.StatusCode != x.status || a.ContentLength != x.length || !bytes.Equal(got, x.want) {
			t.Errorf("%s %s gave %s %d, %d of %d bytes, %v", x.method, x.headers, a.Proto, a.StatusCode, len(got), a.ContentLength, err)
		}
	}
}

// identityFiles makes a certificate for this computer and gives the files with it and its key.
func identityFiles(t *testing.T) (certificate, key string, pool *x509.CertPool) {
	t.Helper()
	k, err := ecdsa.GenerateKey(elliptic.P256(), crand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	ca := issue(t, k, nil, authority)
	c := issue(t, k, &ca, func(*x509.Certificate) {})
	der, err := x509.MarshalPKCS8PrivateKey(k)
	if err != nil {
		t.Fatal(err)
	}
	pool = x509.NewCertPool()
	pool.AddCert(ca.Leaf)
	return fileOf(t, pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: c.Certificate[0]})), fileOf(t, pem.EncodeToMemory(&pem.Block{Type: "PRIVATE KEY", Bytes: der})), pool
}
