package kernel

import "testing"

// A list after many updates that each read it twice has a text of 2^60 terms.
func TestSharedPartsAreCheckedOnce(t *testing.T) {
	list := Var("xs", ListOf(Int))
	last := list
	for i := range int64(60) {
		last = Set(last, Num(i), At(last, Num(i+1)))
	}
	same := Eq(Len(last), Len(last))
	proof := &Step{Rule: Contradiction, Hyps: []int{0, 1}}
	if err := Check(&Env{}, Sequent{Hyps: []*Term{same}, Goal: same}, proof); err != nil {
		t.Error(err)
	}
	bad := Eq(Len(Set(last, Num(0), True())), Num(0))
	if err := Check(&Env{}, Sequent{Hyps: []*Term{same, bad}, Goal: same}, proof); err == nil {
		t.Error("a malformed term passes beside others that share its parts")
	}
}
