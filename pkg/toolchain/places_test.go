package toolchain

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

const places = `use std::errors
use std::fs
use std::fs::tree
use std::io
use std::os
use std::time

fn told(mut out: bytes, why: errors.Problem):
    ensure true
    out.append(why.text())
    out.push('\n')

fn show(mut out: bytes, path: bytes, kind: tree.Kind):
    ensure true
    out.append(path)
    match kind:
        case File:
            out.append(" file")
        case Directory:
            out.append(" directory")
        case Link:
            out.append(" link")
        case Special:
            out.append(" special")

fn tell(mut out: bytes, site: fs.Directory) -> Result[Void, errors.Problem]:
    ensure true
    mut all_ = tree.walk(fs.Directory(site.path.clone()), ".")
    for step in all_:
        match step:
            case Found(path, kind):
                show(mut out, path, kind)
                if kind is File:
                    about = try site.info(path)
                    out.push(' ')
                    out.append(about.size.decimal())
                    out.push(' ')
                    out.append(about.permissions.decimal())
                    out.push(' ')
                    out.append(about.modified.value.toUnix(time.microsecond).decimal())
                    out.push(' ')
                    out.append(try site.read(path))
                out.push('\n')
                if path == "a/skipped":
                    all_.skip()
            case Failed(path, why):
                out.append(path)
                out.push(' ')
                told(mut out, why)
    found = tree.glob(site, "*/*.txt")
    for i in range(len(found)):
        out.append(found[i])
        out.push('\n')
    return Ok

fn change(mut out: bytes) -> Result[Void, errors.Problem]:
    ensure true
    try fs.createDirectories("new/deep/er")
    try fs.createDirectories("new/deep")
    if fs.createDirectories("a/one.txt/x") is Ok:
        out.append("a directory below a file\n")
    mut file = try fs.createNew("new/places")
    if fs.createNew("new/places") is Ok:
        out.append("made again\n")
    try file.write("0123456789")
    try file.writeAt("ab", 3)
    try file.seek(6)
    try file.write("X")
    mut part: bytes = []
    _ = try file.readAt(mut part, 4, 2)
    out.append(part)
    out.push('\n')
    part.clear()
    _ = try file.read(mut part, 100)
    out.append(part)
    out.push('\n')
    try file.truncate(8)
    try fs.setPermissions("new/places", 0o640)
    try fs.setModified("new/places", time.fromUnix(1234567890123456, time.microsecond))
    try fs.link("new/places", "new/second")
    try fs.symlink("places", "new/link")
    out.append(try fs.readLink("new/link"))
    out.push('\n')
    if try fs.isSameFile("new/link", "new/second"):
        out.append("same\n")
    if try fs.isSameFile("a/one.txt", "new/second"):
        out.append("wrongly the same\n")
    link = try fs.linkInfo("new/link")
    show(mut out, "link is a", link.kind)
    out.push('\n')
    about = try file.info()
    out.append(about.size.decimal())
    out.push('\n')
    if fs.info("none") == Err(errors.NotFound):
        out.append("not there\n")
    try fs.removeAll("a")
    try fs.removeAll("a")
    out.append(try fs.absolute("x/../new"))
    out.push('\n')
    mut temporary = try fs.createTemporaryFile("saru-")
    try temporary.file.write("kept")
    if (try fs.read(temporary.path)) == "kept":
        out.append("temporary\n")
    try fs.remove(temporary.path)
    kept = try fs.createTemporaryDirectory("saru-")
    if (try fs.info(kept)).permissions == 0o700:
        out.append("own directory\n")
    try fs.removeAll(kept)
    big = try fs.open("new/places")
    mut section = io.Section(big, 2, 6)
    rest = try io.readAll(mut section, 100)
    out.append(rest)
    out.push('\n')
    return Ok

fn all_(mut out: bytes, dir: bytes) -> Result[Void, errors.Problem]:
    ensure true
    try os.setCurrentDirectory(dir)
    try tell(mut out, fs.Directory("."))
    try change(mut out)
    return Ok

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    match all_(mut out, s):
        case Ok:
            pass
        case Err(why):
            told(mut out, why)
    return out
`

// A program sees a tree of files as Go does, and leaves the one that it should.
func TestPlaces(t *testing.T) {
	t.Parallel()
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	put(t, dir, map[string]string{
		"a/one.txt": "eins", "a/b/two.txt": "", "a/b/c/three": "drei", "a/skipped/x": "", "a/-": "", "z.txt": "last", "b/z.txt": "zz", "b/ü.txt": "u",
	})
	os.Mkdir(filepath.Join(dir, "closed"), 0)
	os.Mkdir(filepath.Join(dir, "empty"), 0o755)
	os.Symlink("../b", filepath.Join(dir, "a", "to b"))
	os.Symlink("nowhere", filepath.Join(dir, "broken"))
	when := time.UnixMicro(1700000000123456)
	os.Chtimes(filepath.Join(dir, "z.txt"), when, when)
	os.Chmod(filepath.Join(dir, "b", "z.txt"), 0o600)

	var want strings.Builder
	filepath.WalkDir(dir, func(p string, d fs.DirEntry, err error) error {
		name, _ := filepath.Rel(dir, p)
		switch {
		case err != nil:
			fmt.Fprintf(&want, "%s permission denied\n", name)
			return nil
		case name == ".":
		case d.IsDir():
			fmt.Fprintf(&want, "%s directory\n", name)
			if name == "a/skipped" {
				return filepath.SkipDir
			}
		case d.Type() == fs.ModeSymlink:
			fmt.Fprintf(&want, "%s link\n", name)
		default:
			i, _ := d.Info()
			b, _ := os.ReadFile(p)
			fmt.Fprintf(&want, "%s file %d %d %d %s\n", name, i.Size(), i.Mode().Perm(), i.ModTime().UnixMicro(), b)
		}
		return nil
	})
	files, _ := fs.Glob(os.DirFS(dir), "*/*.txt")
	fmt.Fprintln(&want, strings.Join(files, "\n"))
	fmt.Fprintf(&want, "2ab5\n789\nplaces\nsame\nlink is a link\n8\nnot there\n%s/new\ntemporary\nown directory\n2ab5\n", dir)

	file := filepath.Join(t.TempDir(), "in")
	os.WriteFile(file, []byte(dir), 0o644)
	out, err := output(t, program(t, places, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), file)
	if err != nil || out != want.String() {
		t.Errorf("%v\n%s\nnot\n%s", err, out, want.String())
	}
	i, err := os.Stat(filepath.Join(dir, "new", "link"))
	if err != nil || i.Size() != 8 || i.Mode() != 0o640 || i.ModTime().UnixMicro() != 1234567890123456 {
		t.Errorf("the new file is %v, %v", i, err)
	}
	if _, err := os.Lstat(filepath.Join(dir, "a")); !os.IsNotExist(err) {
		t.Error("a is still there")
	}
	if b, _ := os.ReadFile(filepath.Join(dir, "b", "z.txt")); string(b) != "zz" {
		t.Error("removing a link to b has removed what is in b")
	}
}
