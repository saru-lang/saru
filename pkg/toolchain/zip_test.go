package toolchain

import (
	"archive/zip"
	"bytes"
	"fmt"
	"io"
	"io/fs"
	"math/rand"
	"os"
	"path/filepath"
	"testing"
	"time"
)

const zipReads = `use std::archive::zip
use std::io
use std::strconv
use std::time

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) >= 0x1000000:
        return out
    match zip.decode(s):
        case Ok(members):
            for i in range(len(members)):
                m = members[i].clone()
                out.append(m.header.name)
                out.push(' ')
                strconv.appendInt(mut out, m.header.permissions)
                out.push(' ')
                strconv.appendInt(mut out, m.header.modified.toUnix(time.millisecond))
                out.push(' ')
                out.append(m.header.comment)
                out.push('\n')
        case Err(_):
            return "broken".clone()
    opened = zip.open(io.Buffer.from(s))
    match opened:
        case Ok(tree):
            walk(tree, ".", 10, mut out)
        case Err(_):
            return "not opened".clone()
    return out

fn walk(tree: zip.Archive[io.Buffer], path: bytes, deep: int, mut out: bytes):
    require deep >= 0
    decreases deep
    match tree.read(path):
        case Ok(data):
            out.append(path)
            out.append(": ")
            out.append(data)
            out.push('\n')
            return
        case Err(_):
            pass
    if deep == 0:
        return
    match tree.list(path):
        case Ok(entries):
            for i in range(len(entries)):
                mut inside: bytes = []
                if path != ".":
                    inside.append(path)
                    inside.push('/')
                inside.append(entries[i].name)
                walk(tree, inside, deep - 1, mut out)
        case Err(_):
            pass
`

const zipWrites = `use std::archive::zip

impl f(s: bytes) -> bytes:
    if len(s) >= 0x1000000:
        return []
    mut files: List[zip.Input] = []
    match zip.decode(s):
        case Ok(members):
            for i in range(len(members)):
                invariant all(f.header.isValid() for f in files) and len(files) <= i
                m = members[i].clone()
                if m.at < 0 or m.compressedSize < 0 or m.size < 0 or not m.header.isValid():
                    return "strange".clone()
                data = zip.extract(s, m, 0x1000000)
                match take data:
                    case Ok(whole):
                        files.push(zip.Input(m.header.clone(), whole))
                    case Err(_):
                        return "broken".clone()
        case Err(_):
            return "no archive".clone()
    if len(files) >= 0x100000000:
        return []
    return zip.encode(files)
`

type zipped struct {
	name, comment string
	mode          fs.FileMode
	data          []byte
}

func zipsOf(t *testing.T) ([]zipped, []byte, time.Time) {
	t.Helper()
	r := rand.New(rand.NewSource(3))
	noise := make([]byte, 5000)
	r.Read(noise)
	changed := time.Date(2024, 2, 29, 23, 59, 58, 0, time.UTC)
	files := []zipped{
		{"a.txt", "first", 0o644, []byte("hello")},
		{"empty", "", 0o600, nil},
		{"dir/", "", fs.ModeDir | 0o755, nil},
		{"dir/deep/noise", "", 0o444, noise},
		{"dir/deep/long", "", 0o755, bytes.Repeat([]byte("again and "), 9000)},
		{"名字.txt", "注释", 0o644, []byte("内容")},
		{"link", "", fs.ModeSymlink | 0o777, []byte("a.txt")},
	}
	var out bytes.Buffer
	w := zip.NewWriter(&out)
	for i, f := range files {
		h := &zip.FileHeader{Name: f.name, Comment: f.comment, Modified: changed, Method: zip.Deflate}
		if h.SetMode(f.mode); i%2 == 0 {
			h.Method = zip.Store
		}
		to, err := w.CreateHeader(h)
		if err == nil {
			_, err = to.Write(f.data)
		}
		if err != nil {
			t.Fatal(err)
		}
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	return files, out.Bytes(), changed
}

func TestZipReadsThoseOfGo(t *testing.T) {
	t.Parallel()
	files, data, changed := zipsOf(t)
	var want bytes.Buffer
	for _, f := range files {
		fmt.Fprintf(&want, "%s %d %d %s\n", f.name, f.mode.Perm(), changed.UnixMilli(), f.comment)
	}
	for _, i := range []int{0, 4, 3, 1, 6, 5} { // in the order of the tree
		fmt.Fprintf(&want, "%s: %s\n", files[i].name, files[i].data)
	}
	// What stands ahead of an archive does not count.
	alike(t, zipReads, append([]byte("#!/bin/sh\n"), data...), bytes.TrimSuffix(want.Bytes(), []byte("\n")))
}

func TestZipWritesForGo(t *testing.T) {
	t.Parallel()
	files, data, changed := zipsOf(t)
	exe := program(t, zipWrites, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	in := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(in, data, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, in)
	if err != nil {
		t.Fatal(err)
	}
	r, err := zip.NewReader(bytes.NewReader([]byte(out)), int64(len(out)))
	if err != nil {
		t.Fatal(err, len(out))
	}
	if len(r.File) != len(files) {
		t.Fatalf("%d files, not %d", len(r.File), len(files))
	}
	for i, f := range r.File {
		w := files[i]
		if f.Name != w.name || f.Comment != w.comment || f.Mode() != w.mode || !f.Modified.Equal(changed) {
			t.Errorf("%q %q %v %v, not %+v", f.Name, f.Comment, f.Mode(), f.Modified, w)
		}
		from, err := f.Open()
		if err != nil {
			t.Fatal(err)
		}
		if got, err := io.ReadAll(from); err != nil || !bytes.Equal(got, w.data) {
			t.Errorf("%s holds something else, %v", w.name, err)
		}
	}
}

const zipTwice = `use std::archive::zip
use std::io
use std::time

impl f(s: bytes) -> bytes:
    if len(s) >= 0x1000000:
        return []
    mut to = zip.Writer.new(io.Buffer.new())
    mut done = to.add(zip.Header("one", zip.File, 0o644, time.fromUnix(1700000000, time.second), ""), s)
    done = to.close()
    done = to.add(zip.Header("two", zip.File, 0o600, time.fromUnix(1700000000, time.second), ""), s)
    done = to.close()
    if done is Err:
        return "not written".clone()
    mut out: bytes = []
    _ = to.inner().readAt(mut out, 100000000, 0)
    return out
`

// A file that is added after the directory needs another directory, which has both.
func TestZipGoesOnAfterItsDirectory(t *testing.T) {
	t.Parallel()
	exe := program(t, zipTwice, bytesToBytes, "f")
	name := filepath.Join(t.TempDir(), "in")
	want := []byte("some text, some text, some text")
	if err := os.WriteFile(name, want, 0o600); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, name)
	if err != nil {
		t.Fatal(err)
	}
	in, err := zip.NewReader(bytes.NewReader([]byte(out)), int64(len(out)))
	if err != nil {
		t.Fatal(err)
	}
	if len(in.File) != 2 {
		t.Fatalf("%d files", len(in.File))
	}
	for _, f := range in.File {
		from, err := f.Open()
		if err != nil {
			t.Fatal(f.Name, err)
		}
		if got, err := io.ReadAll(from); err != nil || !bytes.Equal(got, want) {
			t.Errorf("%s: %q, %v", f.Name, got, err)
		}
	}
}
