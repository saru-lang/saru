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
use std::io
use std::io::fs
use std::os
use std::strconv
use std::strings
use std::time

fn told(mut out: bytes, why: errors.Problem):
    ensure true
    out.append(why.text())
    out.push('\n')

fn show(mut out: bytes, path: bytes, kind: fs.Kind):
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

fn tell(mut out: bytes, tree: os.Directory) -> Result[Void, errors.Problem]:
    ensure true
    mut all_ = fs.walk(os.Directory(tree.path.clone()), ".")
    for step in all_:
        match step:
            case Found(path, kind):
                show(mut out, path, kind)
                if kind is File:
                    about = try tree.info(path)
                    out.push(' ')
                    out.append(strconv.intText(about.size))
                    out.push(' ')
                    out.append(strconv.intText(about.permissions))
                    out.push(' ')
                    out.append(strconv.intText(about.modified.toUnix(time.microsecond)))
                    out.push(' ')
                    out.append(try tree.read(path))
                out.push('\n')
                if path == "a/skipped":
                    all_.skip()
            case Failed(path, why):
                out.append(path)
                out.push(' ')
                told(mut out, why)
    found = fs.glob(tree, "*/*.txt")
    for i in range(len(found)):
        out.append(found[i])
        out.push('\n')
    return Ok

fn change(mut out: bytes) -> Result[Void, errors.Problem]:
    ensure true
    try os.createDirectories("new/deep/er")
    try os.createDirectories("new/deep")
    if os.createDirectories("a/one.txt/x") is Ok:
        out.append("a directory below a file\n")
    mut file = try os.createNew("new/places")
    if os.createNew("new/places") is Ok:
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
    try os.setPermissions("new/places", 0o640)
    try os.setModified("new/places", time.fromUnix(1234567890123456, time.microsecond))
    try os.link("new/places", "new/second")
    try os.symlink("places", "new/link")
    out.append(try os.readLink("new/link"))
    out.push('\n')
    if try os.isSameFile("new/link", "new/second"):
        out.append("same\n")
    if try os.isSameFile("a/one.txt", "new/second"):
        out.append("wrongly the same\n")
    link = try os.linkInfo("new/link")
    show(mut out, "link is a", link.kind)
    out.push('\n')
    about = try file.info()
    out.append(strconv.intText(about.size))
    out.push('\n')
    if os.info("none") == Err(errors.NotFound):
        out.append("not there\n")
    try os.removeAll("a")
    try os.removeAll("a")
    out.append(try os.absolute("x/../new"))
    out.push('\n')
    mut temporary = try os.createTemporaryFile("saru-")
    try temporary.file.write("kept")
    if (try os.read(temporary.path)) == "kept":
        out.append("temporary\n")
    try os.remove(temporary.path)
    kept = try os.createTemporaryDirectory("saru-")
    if (try os.info(kept)).permissions == 0o700:
        out.append("own directory\n")
    try os.removeAll(kept)
    big = try os.open("new/places")
    mut section = io.Section(big, 2, 6)
    rest = try io.readAll(mut section, 100)
    out.append(rest)
    out.push('\n')
    return Ok

fn all_(mut out: bytes, dir: bytes) -> Result[Void, errors.Problem]:
    ensure true
    try os.setCurrentDirectory(dir)
    try tell(mut out, os.Directory("."))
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
