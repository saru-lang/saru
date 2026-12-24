package main

import (
	"bytes"
	"strconv"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

const limit = 1000000

type product struct{ price, supplied, sold int64 }
type item struct{ product, count uint32 }
type order struct {
	customer, from, to uint32
	refunded           bool
	total              int64
}

type shop struct {
	money               []int64
	shelves             []product
	customers, products shared.Index
	items               []item // of all orders, one after the other
	orders              []order
	ns                  []int64
	out                 []byte
}

func (s *shop) say(what string) { s.out = append(append(s.out, what...), '\n') }

func (s *shop) refuse(why string) { s.say("refused: " + why) }

func (s *shop) numbers(p []byte) bool {
	s.ns = s.ns[:0]
	for i := 0; i < len(p); {
		i++
		from := i
		var x int64
		for ; i < len(p) && p[i] >= '0' && p[i] <= '9'; i++ {
			if i-from == 18 {
				return false
			}
			x = x*10 + int64(p[i]-'0')
		}
		if i == from || x > limit || i < len(p) && p[i] != ',' {
			return false
		}
		s.ns = append(s.ns, x)
	}
	return true
}

func (s *shop) order() {
	c, ok := s.customers.Find(s.ns[0])
	if !ok {
		s.refuse("unknown customer")
		return
	}
	from := len(s.items)
	fail := func(why string) {
		s.items = s.items[:from]
		s.refuse(why)
	}
	for i := 1; i < len(s.ns); i += 2 {
		p, ok := s.products.Find(s.ns[i])
		if !ok {
			fail("unknown product")
			return
		}
		s.items = append(s.items, item{p, uint32(s.ns[i+1])})
	}
	var total int64
	added := s.items[from:]
	for _, i := range added {
		p := &s.shelves[i.product]
		var wanted int64
		for _, k := range added {
			if k.product == i.product {
				wanted += int64(k.count)
			}
		}
		if wanted > p.supplied-p.sold {
			fail("not enough in stock")
			return
		}
		total += p.price * int64(i.count)
	}
	if total > s.money[c] {
		fail("not enough money")
		return
	}
	s.money[c] -= total
	for _, i := range added {
		s.shelves[i.product].sold += int64(i.count)
	}
	s.out = strconv.AppendInt(append(s.out, "order "...), int64(len(s.orders)), 10)
	s.out = strconv.AppendInt(append(s.out, " costs "...), total, 10)
	s.out = append(s.out, '\n')
	s.orders = append(s.orders, order{c, uint32(from), uint32(len(s.items)), false, total})
}

func (s *shop) refund() {
	if s.ns[0] >= int64(len(s.orders)) {
		s.refuse("unknown order")
		return
	}
	o := &s.orders[s.ns[0]]
	if o.refunded {
		s.refuse("refunded already")
		return
	}
	s.money[o.customer] += o.total
	for _, i := range s.items[o.from:o.to] {
		s.shelves[i.product].sold -= int64(i.count)
	}
	o.refunded = true
	s.out = strconv.AppendInt(append(s.out, "refunded "...), o.total, 10)
	s.out = append(s.out, '\n')
}

func (s *shop) line(p []byte) {
	if len(p) == 0 {
		return
	}
	end := bytes.IndexByte(p, ',')
	if end < 0 {
		end = len(p)
	}
	if !s.numbers(p[end:]) {
		s.refuse("unreadable")
		return
	}
	switch word, n := string(p[:end]), len(s.ns); {
	case word == "order" && n >= 3 && n < 1000 && n%2 == 1:
		s.order()
	case word == "refund" && n == 1:
		s.refund()
	case word == "customer" && n == 2:
		if _, ok := s.customers.Find(s.ns[0]); ok {
			s.refuse("customer exists")
			return
		}
		if len(s.money) >= limit {
			s.refuse("too many customers")
			return
		}
		s.customers.Add(s.ns[0], uint32(len(s.money)))
		s.money = append(s.money, s.ns[1])
		s.say("welcome")
	case word == "product" && n == 3:
		if _, ok := s.products.Find(s.ns[0]); ok {
			s.refuse("product exists")
			return
		}
		s.products.Add(s.ns[0], uint32(len(s.shelves)))
		s.shelves = append(s.shelves, product{s.ns[1], s.ns[2], 0})
		s.say("stocked")
	default:
		s.refuse("unreadable")
	}
}

func main() {
	in := shared.Input()
	s := shop{customers: shared.NewIndex(), products: shared.NewIndex(), out: make([]byte, 0, len(in))}
	for line := range bytes.SplitSeq(in, []byte{'\n'}) {
		s.line(line)
	}
	shared.Output(s.out)
}
