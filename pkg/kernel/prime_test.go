package kernel

import "testing"

func TestLucasTakesOnlyTrueCertificates(t *testing.T) {
	env := &Env{Defs: map[string]*Def{}}
	scope := map[int]*Term{0: Prime(Num(2)), 1: Prime(Num(3)), 2: Le(Num(0), Num(5))}
	step := func(hyps []int, ns ...int64) *Step {
		s := &Step{Rule: Lucas, Hyps: hyps}
		for _, n := range ns {
			s.Terms = append(s.Terms, Num(n))
		}
		return s
	}
	out, err := Apply(env, scope, step([]int{0, 1}, 7, 3, 2, 3))
	if err != nil || len(out) != 1 || out[0][0].Key() != Prime(Num(7)).Key() {
		t.Fatalf("7 with witness 3 is prime, got %v %v", out, err)
	}
	if _, err := Apply(env, scope, step(nil, 2, 1)); err != nil {
		t.Fatalf("2 is prime: %v", err)
	}
	for name, s := range map[string]*Step{
		"a witness of too small an order": step([]int{0, 1}, 7, 2, 2, 3),
		"a prime of p - 1 left out":       step([]int{0}, 7, 3, 2),
		"a number not known to be prime":  step([]int{0, 2}, 7, 3, 2, 3),
		"a composite number":              step([]int{0, 1}, 9, 2, 2, 3),
		"one":                             step(nil, 1, 1),
		"a prime said twice":              step([]int{0, 0, 1}, 7, 3, 2, 2, 3),
	} {
		if _, err := Apply(env, scope, s); err == nil {
			t.Errorf("took %s", name)
		}
	}
}
