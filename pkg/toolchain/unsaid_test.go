package toolchain

import (
	"fmt"
	"testing"
)

// A check names what no promise speaks of, and is still content.
func TestUnsaid(t *testing.T) {
	const spec = `use std.errors
use std.net
use std.outside

type Count(n: int)

fn nothing(x: int) -> int:
    ensure true

fn failure(x: int) -> Result[int, errors.Problem]:
    ensure result is Ok or errors.possible(result.why)

fn when(x: int) -> Result[int, errors.Problem]:
    ensure (result is Ok) == (x > 0)

fn changed(mut c: Count):
    ensure old(c).n == old(c).n

fn dialed(place: Bytes) -> bool:
    ensure not result or place != ""

fn told(place: Bytes) -> bool:
    ensure not result or outside.dials(acts) == 1

fn said(x: int) -> int:
    return x
`
	const code = `use std.errors
use std.net

impl nothing(x: int) -> int:
    return 3

impl failure(x: int) -> Result[int, errors.Problem]:
    return Ok(3)

impl when(x: int) -> Result[int, errors.Problem]:
    return Ok(3) if x > 0 else Err(errors.Closed)

impl changed(mut c: Count):
    c.n = 0

impl dialed(place: Bytes) -> bool:
    if place == "":
        return false
    return net.dial(place) is Ok

impl told(place: Bytes) -> bool:
    return net.dial(place) is Ok
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	got := ""
	for _, u := range r.Unsaid {
		got += fmt.Sprint(u.Function, u.About, " ")
	}
	if want := "nothing[result] failure[result] changed[c] dialed[acts] "; !r.OK || got != want {
		t.Errorf("got %v and %q, not %q", r.Diagnostics, got, want)
	}
}
