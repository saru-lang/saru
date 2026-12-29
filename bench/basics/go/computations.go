package main

import "math"

func heap(n int) uint64 {
	xs := make([]int64, n)
	x := uint64(2)
	for i := range xs {
		x = following(x)
		xs[i] = int64(x>>33) - 1<<30
	}
	for i := n/2 - 1; i >= 0; i-- {
		siftDown(xs, i)
	}
	for end := n - 1; end > 0; end-- {
		xs[0], xs[end] = xs[end], xs[0]
		siftDown(xs[:end], 0)
	}
	var sum uint64
	for i, x := range xs {
		sum += uint64(x) * uint64(i+1)
	}
	return sum
}

func siftDown(xs []int64, root int) {
	for {
		child := 2*root + 1
		if child >= len(xs) {
			return
		}
		if child+1 < len(xs) && xs[child] < xs[child+1] {
			child++
		}
		if xs[root] >= xs[child] {
			return
		}
		xs[root], xs[child] = xs[child], xs[root]
		root = child
	}
}

type body struct{ x, y, z, vx, vy, vz, mass float64 }

const (
	day  = 0.01
	year = 365.24
)

// The sun has to be worth the same float as in the other languages, which round each product.
var sun = float64(float64(4*math.Pi) * math.Pi)

func planets(steps int) uint64 {
	bodies := [5]body{
		{mass: 1},
		{4.841431442464721, -1.1603200440274284, -0.10362204447112311, 0.001660076642744037, 0.007699011184197404, -6.90460016972063e-5, 0.0009547919384243266},
		{8.34336671824458, 4.124798564124305, -0.4035234171143214, -0.002767425107268624, 0.004998528012349172, 2.3041729757376393e-5, 0.0002858859806661308},
		{12.894369562139131, -15.111151401698631, -0.22330757889265573, 0.002964601375647616, 0.0023784717395948095, -2.9658956854023756e-5, 4.366244043351563e-5},
		{15.379697114850917, -25.919314609987964, 0.17925877295037118, 0.0026806777249038932, 0.001628241700382423, -9.515922545197159e-5, 5.1513890204661145e-5},
	}
	var px, py, pz float64
	for i := range bodies {
		b := &bodies[i]
		b.vx *= year
		b.vy *= year
		b.vz *= year
		b.mass *= sun
		px += float64(b.vx * b.mass)
		py += float64(b.vy * b.mass)
		pz += float64(b.vz * b.mass)
	}
	bodies[0].vx, bodies[0].vy, bodies[0].vz = -px/sun, -py/sun, -pz/sun
	before := energy(&bodies)
	for range steps {
		advance(&bodies)
	}
	return fold(math.Float64bits(before), math.Float64bits(energy(&bodies)))
}

// On some processors, Go computes x*y + z without rounding the product, which gives other sums
// than in the other languages. A conversion to float64 forbids it.
func energy(bodies *[5]body) float64 {
	var e float64
	for i := range bodies {
		a := &bodies[i]
		e += float64(0.5 * a.mass * (float64(a.vx*a.vx) + float64(a.vy*a.vy) + float64(a.vz*a.vz)))
		for j := i + 1; j < len(bodies); j++ {
			b := &bodies[j]
			dx, dy, dz := a.x-b.x, a.y-b.y, a.z-b.z
			e -= a.mass * b.mass / math.Sqrt(float64(dx*dx)+float64(dy*dy)+float64(dz*dz))
		}
	}
	return e
}

func advance(bodies *[5]body) {
	for i := range bodies {
		a := &bodies[i]
		for j := i + 1; j < len(bodies); j++ {
			b := &bodies[j]
			dx, dy, dz := a.x-b.x, a.y-b.y, a.z-b.z
			far := float64(dx*dx) + float64(dy*dy) + float64(dz*dz)
			pull := day / (far * math.Sqrt(far))
			a.vx -= float64(dx * b.mass * pull)
			a.vy -= float64(dy * b.mass * pull)
			a.vz -= float64(dz * b.mass * pull)
			b.vx += float64(dx * a.mass * pull)
			b.vy += float64(dy * a.mass * pull)
			b.vz += float64(dz * a.mass * pull)
		}
	}
	for i := range bodies {
		b := &bodies[i]
		b.x += float64(day * b.vx)
		b.y += float64(day * b.vy)
		b.z += float64(day * b.vz)
	}
}

type particle struct{ x, y, vx, vy int64 }

const width = 1 << 20

func moveParticles(n, steps int) uint64 {
	ps := make([]particle, n)
	x := uint64(1)
	next := func(n int64) int64 {
		x = following(x)
		return int64(x>>33) % n
	}
	for i := range ps {
		ps[i] = particle{next(width), next(width), next(2001) - 1000, next(2001) - 1000}
	}
	for range steps {
		step(ps)
	}
	var sum uint64
	for _, p := range ps {
		for _, x := range []int64{p.x, p.y, p.vx, p.vy} {
			sum = sum*1_000_003 + uint64(x)
		}
	}
	return sum
}

func step(ps []particle) {
	for i := range ps {
		p := ps[i]
		p.vy++
		p.x += p.vx
		p.y += p.vy
		if p.x < 0 {
			p.x, p.vx = -p.x, -p.vx
		}
		if p.x >= width {
			p.x, p.vx = 2*(width-1)-p.x, -p.vx
		}
		if p.y < 0 {
			p.y, p.vy = -p.y, -p.vy
		}
		if p.y >= width {
			p.y, p.vy = 2*(width-1)-p.y, -p.vy
		}
		ps[i] = p
	}
}
