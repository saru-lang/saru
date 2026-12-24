#include "../../shared/cpp/io.h"
#include <array>
#include <cmath>

// Kept apart, multiplications and additions run side by side here and are
// faster than fused ones.
#pragma STDC FP_CONTRACT OFF

struct Body { double x, y, z, vx, vy, vz, mass; };
using Bodies = std::array<Body, 5>;

static Bodies bodies = {{
    {0, 0, 0, 0, 0, 0, 1},
    {4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
     1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05, 9.54791938424326609e-04},
    {8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
     -2.76742510726241176e-03, 4.99852801234917238e-03, 2.30417297573763929e-05, 2.85885980666130812e-04},
    {1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
     2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05, 4.36624404335156298e-05},
    {1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
     2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05, 5.15138902046611451e-05},
}};

static void start() {
  const double pi = 3.141592653589793, year = 365.24;
  double px = 0, py = 0, pz = 0;
  for (Body &b : bodies) {
    b.vx *= year, b.vy *= year, b.vz *= year, b.mass *= 4 * pi * pi;
    px += b.vx * b.mass, py += b.vy * b.mass, pz += b.vz * b.mass;
  }
  bodies[0].vx = -px / bodies[0].mass;
  bodies[0].vy = -py / bodies[0].mass;
  bodies[0].vz = -pz / bodies[0].mass;
}

static void advance() {
  const double day = 0.01;
  for (size_t i = 0; i < bodies.size(); i++) {
    Body &a = bodies[i];
    for (size_t j = i + 1; j < bodies.size(); j++) {
      Body &b = bodies[j];
      double dx = a.x - b.x, dy = a.y - b.y, dz = a.z - b.z;
      double far = dx * dx + dy * dy + dz * dz, pull = day / (far * std::sqrt(far));
      double toB = b.mass * pull, toA = a.mass * pull;
      a.vx -= dx * toB, a.vy -= dy * toB, a.vz -= dz * toB;
      b.vx += dx * toA, b.vy += dy * toA, b.vz += dz * toA;
    }
  }
  for (Body &b : bodies) b.x += day * b.vx, b.y += day * b.vy, b.z += day * b.vz;
}

static double energy() {
  double e = 0;
  for (size_t i = 0; i < bodies.size(); i++) {
    const Body &a = bodies[i];
    e += 0.5 * a.mass * (a.vx * a.vx + a.vy * a.vy + a.vz * a.vz);
    for (size_t j = i + 1; j < bodies.size(); j++) {
      const Body &b = bodies[j];
      double dx = a.x - b.x, dy = a.y - b.y, dz = a.z - b.z;
      e -= a.mass * b.mass / std::sqrt(dx * dx + dy * dy + dz * dz);
    }
  }
  return e;
}

int main(int, char **argv) {
  int64_t steps = number(argv);
  start();
  for (int64_t i = 0; i < steps; i++) advance();
  answer(static_cast<int64_t>(energy() * 1e9));
}
