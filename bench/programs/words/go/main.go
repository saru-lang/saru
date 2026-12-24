package main

import (
	"strconv"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

func main() {
	s := shared.Input()
	at := map[string]int{}
	var keys []string
	var counts []int64
	var word []byte
	for i := 0; i < len(s); {
		if c := s[i] | 32; c < 'a' || c > 'z' {
			i++
			continue
		}
		word = word[:0]
		for ; i < len(s); i++ {
			c := s[i] | 32
			if c < 'a' || c > 'z' {
				break
			}
			word = append(word, c)
		}
		if k, ok := at[string(word)]; ok {
			counts[k]++
			continue
		}
		key := string(word)
		at[key] = len(keys)
		keys = append(keys, key)
		counts = append(counts, 1)
	}
	var out []byte
	for k, key := range keys {
		out = append(out, key...)
		out = append(out, ' ')
		out = append(strconv.AppendInt(out, counts[k], 10), '\n')
	}
	shared.Output(out)
}
