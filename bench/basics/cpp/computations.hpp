#pragma once
#include <array>
#include <bit>
#include <cmath>
#include <numbers>
#include <utility>

#include "base.hpp"

void sift_down(std::vector<std::int64_t>& xs, size_t root, size_t end) {
    for (;;) {
        size_t child = 2 * root + 1;
        if (child >= end) return;
        if (child + 1 < end && xs[child] < xs[child + 1]) child++;
        if (xs[root] >= xs[child]) return;
        std::swap(xs[root], xs[child]);
        root = child;
    }
}

u64 heap(u64 n) {
    std::vector<std::int64_t> xs;
    xs.reserve(n);
    u64 x = 2;
    for (u64 i = 0; i < n; i++) {
        x = following(x);
        xs.push_back(std::int64_t(x >> 33) - 1073741824);
    }
    for (size_t i = n / 2; i-- > 0;) sift_down(xs, i, n);
    for (size_t end = n - 1; end > 0; end--) {
        std::swap(xs[0], xs[end]);
        sift_down(xs, 0, end);
    }
    u64 sum = 0;
    for (u64 i = 0; i < n; i++) sum += u64(xs[i]) * (i + 1);
    return sum;
}

struct Body {
    double x, y, z, vx, vy, vz, mass;
};

constexpr double day = 0.01, year = 365.24, sun = 4 * std::numbers::pi * std::numbers::pi;

double energy(const std::array<Body, 5>& bodies) {
    double e = 0;
    for (size_t i = 0; i < bodies.size(); i++) {
        const Body& a = bodies[i];
        e += 0.5 * a.mass * (a.vx * a.vx + a.vy * a.vy + a.vz * a.vz);
        for (size_t j = i + 1; j < bodies.size(); j++) {
            const Body& b = bodies[j];
            double dx = a.x - b.x, dy = a.y - b.y, dz = a.z - b.z;
            e -= a.mass * b.mass / std::sqrt(dx * dx + dy * dy + dz * dz);
        }
    }
    return e;
}

void advance(std::array<Body, 5>& bodies) {
    for (size_t i = 0; i < bodies.size(); i++) {
        Body& a = bodies[i];
        for (size_t j = i + 1; j < bodies.size(); j++) {
            Body& b = bodies[j];
            double dx = a.x - b.x, dy = a.y - b.y, dz = a.z - b.z;
            double far = dx * dx + dy * dy + dz * dz;
            double pull = day / (far * std::sqrt(far));
            a.vx -= dx * b.mass * pull;
            a.vy -= dy * b.mass * pull;
            a.vz -= dz * b.mass * pull;
            b.vx += dx * a.mass * pull;
            b.vy += dy * a.mass * pull;
            b.vz += dz * a.mass * pull;
        }
    }
    for (Body& b : bodies) {
        b.x += day * b.vx;
        b.y += day * b.vy;
        b.z += day * b.vz;
    }
}

u64 planets(u64 steps) {
    std::array<Body, 5> bodies{{
        {0, 0, 0, 0, 0, 0, 1},
        {4.841431442464721, -1.1603200440274284, -0.10362204447112311, 0.001660076642744037, 0.007699011184197404, -6.90460016972063e-5, 0.0009547919384243266},
        {8.34336671824458, 4.124798564124305, -0.4035234171143214, -0.002767425107268624, 0.004998528012349172, 2.3041729757376393e-5, 0.0002858859806661308},
        {12.894369562139131, -15.111151401698631, -0.22330757889265573, 0.002964601375647616, 0.0023784717395948095, -2.9658956854023756e-5, 4.366244043351563e-5},
        {15.379697114850917, -25.919314609987964, 0.17925877295037118, 0.0026806777249038932, 0.001628241700382423, -9.515922545197159e-5, 5.1513890204661145e-5},
    }};
    double px = 0, py = 0, pz = 0;
    for (Body& b : bodies) {
        b.vx *= year, b.vy *= year, b.vz *= year, b.mass *= sun;
        px += b.vx * b.mass, py += b.vy * b.mass, pz += b.vz * b.mass;
    }
    bodies[0].vx = -px / sun, bodies[0].vy = -py / sun, bodies[0].vz = -pz / sun;
    double before = energy(bodies);
    for (u64 i = 0; i < steps; i++) advance(bodies);
    return fold(std::bit_cast<u64>(before), std::bit_cast<u64>(energy(bodies)));
}

struct Particle {
    std::int64_t x, y, vx, vy;
};

constexpr std::int64_t width = 1048576;

void step(std::vector<Particle>& particles) {
    for (Particle& p : particles) {
        p.vy++;
        p.x += p.vx;
        p.y += p.vy;
        if (p.x < 0) p.x = -p.x, p.vx = -p.vx;
        if (p.x >= width) p.x = 2 * (width - 1) - p.x, p.vx = -p.vx;
        if (p.y < 0) p.y = -p.y, p.vy = -p.vy;
        if (p.y >= width) p.y = 2 * (width - 1) - p.y, p.vy = -p.vy;
    }
}

u64 move_particles(u64 n, u64 steps) {
    u64 x = 1;
    auto next = [&](u64 n) {
        x = following(x);
        return std::int64_t((x >> 33) % n);
    };
    std::vector<Particle> particles;
    for (u64 i = 0; i < n; i++) {
        std::int64_t x = next(width), y = next(width), vx = next(2001) - 1000, vy = next(2001) - 1000;
        particles.push_back({x, y, vx, vy});
    }
    for (u64 i = 0; i < steps; i++) step(particles);
    u64 sum = 0;
    for (const Particle& p : particles)
        for (std::int64_t x : {p.x, p.y, p.vx, p.vy}) sum = sum * 1000003 + u64(x);
    return sum;
}
