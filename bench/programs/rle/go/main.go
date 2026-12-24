package main

import shared "github.com/saru-lang/saru/bench/programs/shared/go"

func main() {
	s := shared.Input()
	out := make([]byte, 0, 2*len(s))
	for i := 0; i < len(s); {
		k := 1
		for i+k < len(s) && k < 255 && s[i+k] == s[i] {
			k++
		}
		out = append(out, byte(k), s[i])
		i += k
	}
	shared.Output(out)
}
