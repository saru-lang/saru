package ir

import "testing"

// Code after a return leads nowhere, so a variable after the join keeps the
// value from the way that can run, without a phi.
func TestNothingLeadsOnFromAReturn(t *testing.T) {
	l := &lowering{compiler: &compiler{}, builder: &builder{Func: &Func{}}}
	l.begin(l.block())
	x := l.emit(Param, 0)
	l.write(0, x)
	yes, no, end := l.block(), l.block(), l.block()
	l.branch(x, yes, no)
	l.begin(yes)
	l.cur.Out = []*Value{x}
	l.cur = nil
	l.begin(l.block())
	l.write(0, l.num(5))
	l.jump(end)
	l.begin(no)
	l.jump(end)
	l.begin(end)
	if v := l.read(0); v != x || len(end.Preds) != 1 {
		t.Fatalf("the join has %d ways in and gives %s", len(end.Preds), v)
	}
}

// A loop after a return has no way in, and nothing in it gives a variable a
// value, not even the loop itself.
func TestALoopAfterAReturn(t *testing.T) {
	l := &lowering{compiler: &compiler{}, builder: &builder{Func: &Func{}}}
	l.begin(l.block())
	l.cur.Out = []*Value{l.emit(Param, 0)}
	l.cur = nil
	l.begin(l.block())
	before, body, back, end := l.block(), l.block(), l.block(), l.block()
	l.jump(before)
	l.begin(before)
	l.jump(body)
	l.cur = body
	l.write(0, l.op(Add, l.read(0), l.num(1)))
	l.jump(back)
	l.begin(back)
	l.branch(l.read(0), body, end)
	l.seal(body)
	l.begin(end)
	if v := l.read(0); v.Op != Start || len(body.Preds) != 0 {
		t.Fatalf("the loop has %d ways in and the variable is %s", len(body.Preds), v)
	}
}
