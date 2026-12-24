package main

import (
	"math"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

const (
	day  = 0.01
	year = 365.24
	sun  = 4 * math.Pi * math.Pi
)

type body struct{ x, y, z, vx, vy, vz, mass float64 }

var bodies = [5]body{
	{0, 0, 0, 0, 0, 0, 1},
	{4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01, 1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05, 9.54791938424326609e-04},
	{8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01, -2.76742510726241176e-03, 4.99852801234917238e-03, 2.30417297573763929e-05, 2.85885980666130812e-04},
	{1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01, 2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05, 4.36624404335156298e-05},
	{1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01, 2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05, 5.15138902046611451e-05},
}

func start() {
	var px, py, pz float64
	for i := range bodies {
		b := &bodies[i]
		b.vx, b.vy, b.vz, b.mass = b.vx*year, b.vy*year, b.vz*year, b.mass*sun
		px += b.vx * b.mass
		py += b.vy * b.mass
		pz += b.vz * b.mass
	}
	s := &bodies[0]
	s.vx, s.vy, s.vz = -px/s.mass, -py/s.mass, -pz/s.mass
}

func advance() {
	for i := range bodies {
		a := &bodies[i]
		for j := i + 1; j < len(bodies); j++ {
			b := &bodies[j]
			dx, dy, dz := a.x-b.x, a.y-b.y, a.z-b.z
			far := dx*dx + dy*dy + dz*dz
			pull := day / (far * math.Sqrt(far))
			toA, toB := a.mass*pull, b.mass*pull
			a.vx -= dx * toB
			a.vy -= dy * toB
			a.vz -= dz * toB
			b.vx += dx * toA
			b.vy += dy * toA
			b.vz += dz * toA
		}
	}
	for i := range bodies {
		b := &bodies[i]
		b.x += day * b.vx
		b.y += day * b.vy
		b.z += day * b.vz
	}
}

func energy() (e float64) {
	for i := range bodies {
		a := &bodies[i]
		e += 0.5 * a.mass * (a.vx*a.vx + a.vy*a.vy + a.vz*a.vz)
		for j := i + 1; j < len(bodies); j++ {
			b := &bodies[j]
			dx, dy, dz := a.x-b.x, a.y-b.y, a.z-b.z
			e -= a.mass * b.mass / math.Sqrt(dx*dx+dy*dy+dz*dz)
		}
	}
	return e
}

func main() {
	start()
	for range shared.Number() {
		advance()
	}
	shared.Answer(int64(energy() * 1e9))
}
