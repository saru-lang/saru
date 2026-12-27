package frontend

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/std"
)

// The library can give a List[T] methods only for a T that is never u8: List[u8] is
// bytes, which have their own.
func TestMethodsOfListsAreNoneOfTexts(t *testing.T) {
	t.Parallel()
	const head = `interface Named:
    fn name(self) -> bytes

interface Sized:
    fn count(self) -> int

impl bytes implements Named:
    impl name(self) -> bytes:
        return "text"
`
	const list = `
impl List[T] implements Named:
    impl name(self) -> bytes:
        return "list"
`
	const refused = "a List[T] cannot have methods where T may be u8"
	for name, c := range map[string]struct{ code, says string }{
		"any type": {list, refused},
		"a bound that u8 meets": {`
impl u8 implements Sized:
    impl count(self) -> int:
        return 8
` + strings.Replace(list, "[T]", "[T: Sized]", 1), refused},
		"a bound that it does not meet": {strings.Replace(list, "[T]", "[T: Sized]", 1), ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			spec := "pub fn bytes.name(self) -> bytes:\n    return \"text\"\n\npub fn List.name[T](self) -> bytes:\n    return \"list\"\n\npub fn int.count(self) -> int:\n    return 8\n"
			if strings.Contains(c.code, "[T: Sized]") {
				spec = strings.Replace(spec, "[T]", "[T: Sized]", 1)
			}
			i := strings.Index(head, "impl bytes")
			_, d := Load(&Package{Std: true, Path: "std/named", Files: map[string]string{"spec.sa": head[:i] + spec, "named.sa": head[i:] + c.code}}, std.Module)
			if c.says == "" && d != nil || c.says != "" && (d == nil || !strings.Contains(d.Message, c.says)) {
				t.Errorf("got %v, not %q", d, c.says)
			}
		})
	}
}

// Promises see a list of the entries of a Map as the Map. So an entry must have no
// methods that a list of it would need, or there would be two for one value.
func TestAnEntryOfAMapHasNoMethodsOfTheLibrary(t *testing.T) {
	t.Parallel()
	_, d := Load(&Package{Std: true, Path: "std/named", Files: map[string]string{
		"spec.sa":  "use std::map\n\ninterface Sized:\n    fn count(self) -> int\n\npub fn map.Entry.count[K, V](self) -> int:\n    return 1\n",
		"named.sa": "use std::map\n\nimpl map.Entry[K, V] implements Sized:\n    impl count(self) -> int:\n        return 1\n",
	}}, std.Module)
	if d == nil || !strings.Contains(d.Message, "an Entry of a Map cannot have these methods") {
		t.Errorf("got %v", d)
	}
}
