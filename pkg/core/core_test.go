package core

import (
	"strings"
	"testing"
)

// failure gives the message about two types.
func failure(a, b *Type) (d *Diagnostic) {
	defer Catch(&d)
	Fail(Pos{}, "type", "expected %s, found %s", a, b)
	return nil
}

func TestTypesInAMessageDiffer(t *testing.T) {
	named := func(name string) *Type { return &Type{Kind: Named, Name: name} }
	list := func(k TypeKind, of *Type) *Type { return &Type{Kind: k, Elem: of} }
	for _, c := range []struct {
		a, b *Type
		want string
	}{
		{named("Session[fake.Fake~]"), named("Session[fake.Fake]"), "expected Session[impl fake.Fake], found Session[fake.Fake]" + asStored},
		{named("Box~[Fake]"), named("Box[Fake~]"), "expected impl Box[Fake], found Box[impl Fake]" + asStored},
		{list(Vec, named("A")), list(List, named("A")), "expected List[A] as code stores it, found List[A]"},
		{&Type{Kind: I64}, &Type{Kind: Int}, "expected int as code stores it, found int"},
		{named("Fake~"), &Type{Kind: Bool}, "expected Fake, found bool"},
	} {
		got := failure(c.a, c.b).Message
		if got != c.want {
			t.Errorf("got %q, want %q", got, c.want)
		}
		sides := strings.Split(strings.TrimPrefix(strings.TrimSuffix(got, asStored), "expected "), ", found ")
		if sides[0] == sides[1] {
			t.Errorf("%q shows one text twice", got)
		}
	}
}
