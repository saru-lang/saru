package toolchain

import (
	"archive/tar"
	"bytes"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

const tarReads = `use std::archive::tar
use std::errors
use std::io
use std::strconv
use std::time

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut from = tar.Unpacking.new(io.Buffer.of(s))
    for _ in range(1000):
        found = from.next()
        match take found:
            case Ok(entry):
                match take entry:
                    case Some(one):
                        out.append(one.header.name)
                        match one.header.kind:
                            case Symlink(to):
                                out.append(" -> ")
                                out.append(to)
                            case Link(to):
                                out.append(" = ")
                                out.append(to)
                            case _:
                                pass
                        numbers = [one.header.permissions, time.unix(one.header.changed, time.millisecond), one.header.user, one.header.group, one.length]
                        for i in range(5):
                            out.push(' ')
                            strconv.appendInt(mut out, numbers[i])
                        out.push(' ')
                        out.append(one.header.owner)
                        out.push('\n')
                    case None:
                        break
            case Err(why):
                out.append(errors.text(why))
                return out
    match tar.open(io.Buffer.of(s)):
        case Ok(tree):
            paths: List[bytes] = ["short", "again", "dir/name"]
            for i in range(len(paths)):
                match tree.read(paths[i]):
                    case Ok(data):
                        out.append(data)
                        out.push('\n')
                    case Err(why):
                        out.append(errors.text(why))
        case Err(why):
            out.append(errors.text(why))
    return out
`

const tarWrites = `use std::archive::tar
use std::io

impl f(s: bytes) -> bytes:
    mut to = tar.Packing.new(io.Buffer.new())
    mut from = tar.Unpacking.new(io.Buffer.of(s))
    for _ in range(1000):
        found = from.next()
        match take found:
            case Ok(entry):
                match take entry:
                    case Some(one):
                        if one.length < 0 or one.length >= tar.limit or not tar.isSound(one.header):
                            return "strange".clone()
                        if not one.header.kind is tar.File and one.length != 0:
                            return "strange".clone()
                        begun = to.start(one.header, one.length)
                        if begun is Err:
                            return "not begun".clone()
                        mut data: bytes = []
                        for _ in range(1000):
                            got = from.read(mut data, 100000)
                            if got is Err or got.value == 0:
                                break
                        wrote = to.write(data)
                        if wrote is Err:
                            return "not written".clone()
                    case None:
                        break
            case Err(_):
                return "broken".clone()
    _ = to.finish()
    mut out: bytes = []
    _ = to.to.readAt(mut out, 100000000, 0)
    return out
`

type packed struct {
	tar.Header
	data string
}

func tarsOf(t *testing.T, format tar.Format) ([]packed, []byte) {
	t.Helper()
	at := time.Unix(1700000000, 0)
	files := []packed{
		{tar.Header{Name: "short", Typeflag: tar.TypeReg, Mode: 0o644, Uid: 501, Gid: 20, Uname: "somebody"}, "hello"},
		{tar.Header{Name: "again", Typeflag: tar.TypeLink, Linkname: "short", Mode: 0o644}, ""},
		{tar.Header{Name: "dir/", Typeflag: tar.TypeDir, Mode: 0o755}, ""},
		{tar.Header{Name: "dir/name", Typeflag: tar.TypeReg, Mode: 0o600}, strings.Repeat("0123456789", 1000)},
		{tar.Header{Name: strings.Repeat("long/", 25) + "name", Typeflag: tar.TypeReg, Mode: 0o600}, "x"},
		{tar.Header{Name: strings.Repeat("much/longer/", 40) + "名字", Typeflag: tar.TypeReg, Mode: 0o600, Uid: 3000000}, "y"},
		{tar.Header{Name: "link", Typeflag: tar.TypeSymlink, Linkname: strings.Repeat("far/", 50), Mode: 0o777}, ""},
		{tar.Header{Name: "full", Typeflag: tar.TypeReg, Mode: 0o644}, strings.Repeat("a", 512)},
	}
	var out bytes.Buffer
	w := tar.NewWriter(&out)
	for i := range files {
		h := files[i].Header
		h.ModTime, h.Size, h.Format = at, int64(len(files[i].data)), format
		if format == tar.FormatPAX {
			h.ModTime = at.Add(125 * time.Millisecond)
		}
		files[i].Header = h
		if err := w.WriteHeader(&h); err != nil {
			t.Fatal(err)
		}
		if _, err := io.WriteString(w, files[i].data); err != nil {
			t.Fatal(err)
		}
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	return files, out.Bytes()
}

func TestTarReadsThoseOfGo(t *testing.T) {
	t.Parallel()
	for _, format := range []tar.Format{tar.FormatPAX, tar.FormatGNU} {
		files, data := tarsOf(t, format)
		var want bytes.Buffer
		for _, f := range files {
			want.WriteString(f.Name)
			switch f.Typeflag {
			case tar.TypeSymlink:
				want.WriteString(" -> " + f.Linkname)
			case tar.TypeLink:
				want.WriteString(" = " + f.Linkname)
			}
			fmt.Fprintf(&want, " %d %d %d %d %d %s\n", f.Mode, f.ModTime.UnixMilli(), f.Uid, f.Gid, f.Size, f.Uname)
		}
		fmt.Fprintf(&want, "%s\n%s\n%s", files[0].data, files[0].data, files[3].data)
		alike(t, tarReads, data, want.Bytes())
	}
}

func TestTarWritesForGo(t *testing.T) {
	t.Parallel()
	files, data := tarsOf(t, tar.FormatPAX)
	exe := program(t, tarWrites, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	in := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(in, data, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, in)
	if err != nil {
		t.Fatal(err)
	}
	r := tar.NewReader(strings.NewReader(out))
	for _, f := range files {
		h, err := r.Next()
		if err != nil {
			t.Fatal(err, len(out))
		}
		if h.Name != f.Name || h.Typeflag != f.Typeflag || h.Linkname != f.Linkname || h.Mode != f.Mode ||
			h.Uid != f.Uid || h.Uname != f.Uname || !h.ModTime.Equal(f.ModTime) {
			t.Errorf("%+v, not %+v", h, f.Header)
		}
		if got, err := io.ReadAll(r); err != nil || string(got) != f.data {
			t.Errorf("%s holds something else, %v", f.Name, err)
		}
	}
	if _, err := r.Next(); err != io.EOF {
		t.Error(err)
	}
}
