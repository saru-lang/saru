package packages

import (
	"strings"
	"testing"
)

func TestManifest(t *testing.T) {
	t.Parallel()
	m, err := parse(`# what it is
[package]
name = "weather" # short
saru = "0.4.0"

[ dependencies ]
toml = "github.com/owner/saru-toml 1.2.0"
"shapes"="../shapes"

[replace]
"github.com/owner/base" = "../base"
`+"\"github.com/owner/other\" = \"example.com/fork 0.1.0\"\r\n", "0.4.0")
	if err != nil {
		t.Fatal(err)
	}
	if m.name != "weather" || m.saru != "0.4.0" || len(m.needs) != 2 || len(m.replace) != 2 ||
		m.needs[0] != (Need{"toml", "github.com/owner/saru-toml", "1.2.0"}) || m.needs[1] != (Need{Name: "shapes", Source: "../shapes"}) ||
		m.replace["github.com/owner/base"] != (Need{Source: "../base"}) || m.replace["github.com/owner/other"] != (Need{Source: "example.com/fork", Version: "0.1.0"}) {
		t.Errorf("%+v", m)
	}
}

// What is no part of saru.toml is refused with its place, and so is whatever
// would lead out of the places that packages have.
//
// [spec: packages/refuses-what-it-does-not-know]
func TestManifestIsRefused(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ text, want string }{
		{"a = \"b\"", "saru.toml:1:1: a stands in no table"},
		{"[package]\nauthor = \"x\"", "saru.toml:2:1: [package] has no key"},
		{"[tool]", "saru.toml:1:1: there is no table"},
		{"[package]\n[package]", "saru.toml:2:1: [package] is there already, in line 1"},
		{"[package.x]", "a key with a dot"},
		{"[[package]]", "no lists"},
		{"[package", "] is missing"},
		{"[]", "a key takes"},
		{"[\"\"]", "a table has a name"},
		{"[package] x", "saru.toml:1:11: only a comment"},
		{"[package]\nname = weather", "saru.toml:2:8: a value is"},
		{"[package]\nname = 'weather'", "a value is"},
		{"[package]\nname = 1", "a value is"},
		{"[package]\nname = [\"weather\"]", "a value is"},
		{"[package]\nname = \"\"\"weather\"\"\"", "one line"},
		{"[package]\nname = \"weather", "is missing at the end"},
		{"[package]\nname = \"we\\u0061ther\"", "saru.toml:2:11: there is no \\"},
		{"[package]\nname = \"a\" \"b\"", "only a comment"},
		{"[package]\nname", "= is missing"},
		{"[package]\nname.x = \"a\"", "a key with a dot"},
		{"[package]\n# \x1b[2J", "saru.toml:2:3: this is no text"},
		{"[package]\n# \xff", "saru.toml:2:3: this is no text"},
		{"[package]\nname = \"Weather\"", "saru.toml:2:8: \"Weather\" cannot be the name"},
		{"[package]\nname = \"../x\"", "cannot be the name"},
		{"[package]\nsaru = \"0.4\"", "is no version"},
		{"[package]\nsaru = \"0.5.0\"", "written for Saru 0.5.0, and this is Saru 0.4.0"},
		{"[package]\nsaru = \"0.5.0\"\nnew = \"x\"\n[more]", "written for Saru 0.5.0"},
		{"[dependencies]\nnum = \"example.com/num 1.0.0\"\n\"num\" = \"../num\"", "saru.toml:3:1: num is given twice, first in line 2"},
		{"[dependencies]\nstd = \"../num\"", "saru.toml:2:1: \"std\" cannot be the name"},
		{"[dependencies]\nmatch = \"../num\"", "cannot be the name"},
		{"[dependencies]\n\"../x\" = \"../num\"", "cannot be the name"},
		{"[dependencies]\nnum = \"example.com/num\"", "saru.toml:2:7: \"\" is no version"},
		{"[dependencies]\nnum = \"example.com/num ../../x\"", "is no version"},
		{"[dependencies]\nnum = \"example.com/num  1.0.0\"", "is no version"},
		{"[dependencies]\nnum = \"example.com/num ^1.0.0\"", "is no version"},
		{"[dependencies]\nnum = \"example.com/num 1.0.0 x\"", "is no version"},
		{"[dependencies]\nnum = \"example.com/../../x 1.0.0\"", "no place"},
		{"[dependencies]\nnum = \"--upload-pack=x 1.0.0\"", "no place"},
		{"[dependencies]\nnum = \"ext::sh 1.0.0\"", "no place"},
		{"[dependencies]\nnum = \"example.com:80/x 1.0.0\"", "no place"},
		{"[dependencies]\nnum = \"/etc\"", "no place"},
		{"[dependencies]\nnum = \"./num\"", "no place"},
		{"[dependencies]\nnum = \"../a/../../b\"", "by its path alone"},
		{"[dependencies]\nnum = \"../a@1.0.0\"", "by its path alone"},
		{"[dependencies]\nnum = \"../a 1.0.0\"", "by its path alone"},
		{"[replace]\nnum = \"../num\"", "saru.toml:2:1: \"num\" is no source"},
		{"[replace]\n\"example.com/num\" = \"num\"", "no place"},
		{"[replace]\n\"example.com/num\" = \"example.com/num\"", "is no version"},
	} {
		if _, err := parse(c.text, "0.4.0"); err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%q: %v, not %q", c.text, err, c.want)
		}
	}
	if _, err := parse("[package]\nsaru = \"0.5.0\"", ""); err != nil {
		t.Errorf("a saru without a version refuses a package: %v", err)
	}
}

// A change leaves the rest of the file as it is.
func TestManifestIsChanged(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ before, name, value, after string }{
		{"", "a", "../a", "[dependencies]\na = \"../a\"\n"},
		{"# mine\n[package]\nname = \"x\"\n\n\n", "a", "../a", "# mine\n[package]\nname = \"x\"\n\n[dependencies]\na = \"../a\"\n"},
		{"[dependencies]", "a", "../a", "[dependencies]\na = \"../a\"\n"},
		{"[dependencies]\nb = \"../b\" # b\n\n[package]\nname = \"a\"\n", "a", "../a", "[dependencies]\nb = \"../b\" # b\na = \"../a\"\n\n[package]\nname = \"a\"\n"},
		{"[package]\nname = \"a\"\n[dependencies]\n\"a\"  = \"../x\"\t# a\r\n", "a", "../a", "[package]\nname = \"a\"\n[dependencies]\n\"a\"  = \"../a\"\t# a\r\n"},
	} {
		m, err := parse(c.before, "")
		if err != nil {
			t.Fatal(err)
		}
		if got := m.set(needsTable, c.name, c.value); got != c.after {
			t.Errorf("%q becomes %q, not %q", c.before, got, c.after)
		}
	}
}

func TestNewFormOfTheFormerManifest(t *testing.T) {
	t.Parallel()
	got := newForm("# mine\n\ntoml = github.com/owner/saru-toml 1.2.0   # read files\nshapes = ../shapes\nodd line\x1b[2J\r\n", "0.4.0")
	want := `[package]
saru = "0.4.0"

[dependencies]
# mine

toml = "github.com/owner/saru-toml 1.2.0" # read files
shapes = "../shapes"
# odd line[2J
`
	if got != want {
		t.Errorf("%s\nnot\n%s", got, want)
	}
	if _, err := parse(got, "0.4.0"); err != nil {
		t.Error(err)
	}
}
