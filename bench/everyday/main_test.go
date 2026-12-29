package main

import (
	"strings"
	"testing"
	"time"

	"github.com/saru-lang/saru/bench/measure"
)

// Each program gives on small data what the one in Go gives, and what those tools give that
// this computer has.
func TestAllGiveTheSame(t *testing.T) {
	t.Chdir("../..")
	t.Setenv("LC_ALL", "C")
	b, err := newBench(true)
	if err != nil {
		t.Fatal(err)
	}
	defer b.end()
	for _, task := range tasks {
		t.Run(task.name, func(t *testing.T) {
			if _, err := b.prepare(task); err != nil {
				t.Fatal(err)
			}
		})
	}
}

func TestServersAnswer(t *testing.T) {
	t.Chdir("../..")
	b, err := newBench(true)
	if err != nil {
		t.Fatal(err)
	}
	defer b.end()
	for _, l := range []int{saru, golang} {
		exe, err := b.build(serverName, l)
		if err != nil {
			t.Fatal(err)
		}
		if s := measure.Server(service, 2, 50*time.Millisecond, exe); s.Rate == 0 {
			t.Errorf("the server in %s answers nothing", languages[l])
		}
	}
}

func TestSameJSON(t *testing.T) {
	const ours = `{"a": 1, "b": [1.5, 10], "c": {"d": "x"}}`
	for _, c := range []struct {
		other  string
		differ string // a part of the message, if they do
	}{
		{`{"c": {"d": "x"}, "b": [1.5, 10.0], "a": 1, "e": null}`, ""},
		{`{"a": 1, "b": [1.5000000000000002, 10], "c": {"d": "x"}}`, ""},
		{`{"a": 1, "b": [1.51, 10], "c": {"d": "x"}}`, ".b[0]"},
		{`{"a": 1, "b": [1.5], "c": {"d": "x"}}`, ".b is"},
		{`{"a": 1, "b": [1.5, 10], "c": {"d": "x"}, "e": 0}`, ".e"},
		{`{"a": 1, "b": [1.5, 10], "c": {}}`, ".c.d"},
	} {
		switch err := sameJSON([]byte(ours), []byte(c.other)); {
		case c.differ == "" && err != nil:
			t.Errorf("%s: %v", c.other, err)
		case c.differ != "" && (err == nil || !strings.Contains(err.Error(), c.differ)):
			t.Errorf("%s: %v and not %s", c.other, err, c.differ)
		}
	}
}

func TestNearPixels(t *testing.T) {
	if err := nearPixels([]byte{10, 20}, []byte{11, 19}); err != nil {
		t.Error(err)
	}
	if err := nearPixels([]byte{10, 20}, []byte{11, 23}); err == nil {
		t.Error("a mean of 2 is near")
	}
	if err := nearPixels([]byte{10}, []byte{10, 20}); err == nil {
		t.Error("pictures of two sizes are near")
	}
}
