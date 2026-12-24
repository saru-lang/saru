package main

import "github.com/saru-lang/saru/bench/shared"

func main() {
	s := shared.Input()
	var out []byte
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
