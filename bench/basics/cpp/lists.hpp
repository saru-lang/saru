#pragma once
#include <algorithm>
#include <bit>
#include <numeric>
#include <ranges>

#include "base.hpp"

inline u64 total(const std::vector<u64>& xs) { return std::accumulate(xs.begin(), xs.end(), u64{0}); }

u64 equal(const Bytes& a, const Bytes& b) { return a == b ? fold(1, a.size()) : 0; }

struct Node {
    u64 a, b, c, d;
};

u64 arena(u64 n) {
    std::vector<Node> nodes;
    nodes.reserve(n);
    for (u64 i = 0; i < n; i++) nodes.push_back({i, mix(i), i + 1, mix(i + 1)});
    u64 sum = fold(nodes.size() - 1, nodes.size());
    for (const Node& n : nodes) sum = absorb(absorb(absorb(absorb(sum, n.a), n.b), n.c), n.d);
    return sum;
}

u64 both(const std::vector<u64>& a, const std::vector<u64>& b) {
    auto c = a;
    for (size_t i = 0; i < c.size(); i++) c[i] &= b[i];
    u64 ones = 0;
    for (u64 x : c) ones += std::popcount(x);
    return ones;
}

std::vector<u64> make_bits(u64 n, u64 from) {
    std::vector<u64> out((n + 63) / 64);
    for (u64 i = 0; i < n; i++)
        if (mix(i + from) % 2 == 0) out[i / 64] |= u64{1} << i % 64;
    return out;
}

u64 sort_texts(u64 times) {
    std::vector<std::string> base;
    for (u64 i = 0; i < 256; i++) base.push_back("key_" + std::to_string(i * 2654435761 % 1000003 + 1000000));
    u64 sum = 0;
    for (u64 p = 0; p < times; p++) {
        auto sorted = base;
        std::ranges::sort(sorted);
        u64 part = 0;
        for (size_t i = 0; i < sorted.size(); i++) {
            for (unsigned char c : sorted[i]) part = part * 31 + c;
            if (i + 1 < sorted.size() && sorted[i + 1] < sorted[i]) part += i + 1;
        }
        sum += part;
    }
    return sum;
}

u64 sort_numbers(u64 times) {
    u64 sum = 0;
    for (u64 p = 0; p < times; p++) {
        std::vector<u64> xs;
        xs.reserve(4096);
        for (u64 i = 0; i < 4096; i++) xs.push_back(mix(p << 12 | i));
        std::ranges::sort(xs);
        u64 part = 0;
        for (size_t i = 0; i < xs.size(); i++) {
            part = part * 31 + xs[i];
            if (i + 1 < xs.size() && xs[i + 1] < xs[i]) part += i + 1;
        }
        sum += part;
    }
    return sum;
}

u64 push_bytes(u64 n) {
    Bytes out;
    for (u64 i = 0; i < n; i++) out.push_back(std::uint8_t(i));
    return out.size() ^ out[n / 2];
}

u64 replace(u64 n) {
    std::vector<u64> xs(4096);
    for (u64 i = 0; i < n; i++) xs[i * 7 & 4095] = i;
    return xs[0] ^ xs[4095];
}

u64 push_pop(u64 n) {
    std::vector<u64> xs;
    for (u64 i = 0; i < n; i++) xs.push_back(i);
    u64 sum = 0;
    for (u64 i = 0; i < n; i++) {
        sum += xs.back();
        xs.pop_back();
    }
    return sum;
}

u64 push(u64 n) {
    std::vector<u64> xs;
    for (u64 i = 0; i < n; i++) xs.push_back(i);
    return xs.size() ^ xs.back();
}

u64 chain(const std::vector<u64>& xs, u64 least) {
    auto chosen = xs | std::views::filter([=](u64 x) { return (x & 0xffff) >= least; }) |
                  std::views::transform([](u64 x) { return x * 0x9e3779b97f4a7c15 ^ 0xbf58476d1ce4e5b9; });
    u64 sum = start;
    for (u64 x : chosen) sum = fold(sum, x);
    return sum;
}

std::vector<u64> make_chained(u64 n) {
    std::vector<u64> out;
    for (u64 i = 0; i < n; i++) out.push_back(mix(i + 0x517cc1b7));
    return out;
}
