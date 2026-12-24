package main

import (
	"bytes"
	"strconv"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

const limit = 1000000000000000000

type account struct{ id, balance int64 }

func numbers(line []byte) (v [3]int64, n int) {
	for i := 0; ; i++ {
		from := i
		var x int64
		for ; i < len(line) && line[i] >= '0' && line[i] <= '9'; i++ {
			if i-from == 18 {
				return v, 0
			}
			x = x*10 + int64(line[i]-'0')
		}
		if i == from || n == 3 {
			return v, 0
		}
		v[n] = x
		n++
		if i == len(line) {
			return v, n
		}
		if line[i] != ',' {
			return v, 0
		}
	}
}

func main() {
	var book []account
	index := map[int64]uint32{}
	s := shared.Input()
	for more := true; more; {
		var line []byte
		if i := bytes.IndexByte(s, '\n'); i >= 0 {
			line, s = s[:i], s[i+1:]
		} else {
			line, more = s, false
		}
		switch v, n := numbers(line); n {
		case 2:
			if _, ok := index[v[0]]; !ok {
				index[v[0]] = uint32(len(book))
				book = append(book, account{v[0], v[1]})
			}
		case 3:
			a, known := index[v[0]]
			b, alsoKnown := index[v[1]]
			if !known || !alsoKnown || a == b {
				continue
			}
			from, to := &book[a], &book[b]
			if v[2] <= 0 || v[2] > from.balance || to.balance+v[2] > limit {
				continue
			}
			from.balance -= v[2]
			to.balance += v[2]
		}
	}
	var out []byte
	for _, a := range book {
		out = append(strconv.AppendInt(out, a.id, 10), ',')
		out = append(strconv.AppendInt(out, a.balance, 10), '\n')
	}
	shared.Output(out)
}
