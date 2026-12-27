package main

import (
	"errors"
	"fmt"
)

var ErrUnknown = errors.New("no such account")

type TooLittle struct{ Held int }

func (e TooLittle) Error() string {
	return fmt.Sprintf("only %d there", e.Held)
}

func withdraw(bank map[string]int, name string, amount int) (int, error) {
	held, ok := bank[name]
	if !ok {
		return 0, ErrUnknown
	}
	if held < amount {
		return 0, TooLittle{held}
	}
	bank[name] = held - amount
	return bank[name], nil
}

func main() {
	bank := map[string]int{"ann": 50, "bob": 20}
	for _, name := range []string{"ann", "bob", "cid"} {
		left, err := withdraw(bank, name, 30)
		if err != nil {
			fmt.Printf("%s: %v\n", name, err)
			continue
		}
		fmt.Printf("%s has %d left\n", name, left)
	}
}
