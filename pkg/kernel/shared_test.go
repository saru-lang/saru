package kernel

import (
	"strings"
	"testing"
)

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

// A type that comes after a proof was accepted is looked at as well.
func TestEndlessTypeAfterAProof(t *testing.T) {
	env := &Env{Data: map[Sort]*Data{"Leaf": {Variants: []Variant{{Name: "Leaf"}}}}}
	same := Eq(Num(1), Num(1))
	claim := Sequent{Hyps: []*Term{same}, Goal: same}
	proof := &Step{Rule: Contradiction, Hyps: []int{0, 1}}
	if err := Check(env, claim, proof); err != nil {
		t.Fatal(err)
	}
	env.Data["Endless"] = &Data{Variants: []Variant{{Name: "Endless", Fields: []Sort{"Endless"}}}}
	if err := Check(env, claim, proof); err == nil || !strings.Contains(err.Error(), "no finite value") {
		t.Error("a type without a finite value is taken after the first proof:", err)
	}
}
