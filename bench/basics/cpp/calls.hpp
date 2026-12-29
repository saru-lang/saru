#pragma once
#include <expected>
#include <variant>

#include "base.hpp"

struct DivisionByZero {
    std::uint32_t at;
};
struct Overflow {
    std::uint32_t code;
};
struct OutOfRange {
    u64 number;
};
using Failure = std::variant<DivisionByZero, Overflow, OutOfRange>;

std::expected<u64, Failure> descend(std::uint32_t depth, u64 x, bool fails, std::uint32_t tag) {
    if (depth == 0) {
        if (!fails) return (x ^ 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9;
        switch (tag % 3) {
        case 0: return std::unexpected(DivisionByZero{tag});
        case 1: return std::unexpected(Overflow{tag + 1});
        default: return std::unexpected(OutOfRange{x});
        }
    }
    u64 next = x + depth * u64{0x517cc1b7} ^ x >> 13;
    auto inner = descend(depth - 1, next, fails, tag);
    if (!inner) return inner;
    return (*inner ^ next) + depth * 0x100000001b3;
}

u64 failing(u64 n) {
    u64 sum = start;
    for (u64 i = 0; i < n; i++) {
        auto got = descend(8, i * 0x9e3779b97f4a7c15 + 17, i % 50 == 0, std::uint32_t(i));
        u64 x;
        if (got) x = *got;
        else if (auto f = std::get_if<DivisionByZero>(&got.error())) x = f->at ^ 0x1111;
        else if (auto f = std::get_if<Overflow>(&got.error())) x = f->code ^ 0x2222;
        else x = std::get<OutOfRange>(got.error()).number ^ 0x3333;
        sum = fold(sum, x);
    }
    return sum;
}

inline u64 scored(u64 sum, u64 x, u64 bias) {
    u64 t = (sum ^ x * bias) + 0x517cc1b727220a95;
    return (t ^ t >> 27) * 0x94d049bb133111eb;
}

struct Mixer {
    u64 bias;
    u64 score(u64 sum, u64 x) const { return scored(sum, x, bias); }
};

struct Other {
    u64 bias;
    u64 score(u64 sum, u64 x) const { return scored(sum, x, bias) ^ 0x123456789abcdef0; }
};

template <typename Scorer>
u64 score_all(const Scorer& scorer, u64 n) {
    u64 sum = start;
    for (u64 i = 0; i < n; i++) sum = scorer.score(sum, i + (sum >> 33));
    return sum;
}

u64 score(u64 n) {
    return n % 2 == 0 ? score_all(Mixer{0x9e3779b97f4a7c15}, n) : score_all(Other{0xbf58476d1ce4e5b9}, n);
}

struct Slot {
    std::vector<u64> numbers;
    std::string label;
    std::vector<u64> left, right;
};

Slot make_slot(u64 step) {
    u64 h = mix(step + 0x243f6a8885a308d3), rest = h >> 2;
    u64 size = h % 4 < 2 ? 4 + rest % 29 : h % 4 == 2 ? 33 + rest % 96 : 129 + rest % 128;
    Slot s;
    s.numbers.reserve(size);
    for (u64 k = 0; k < size; k++) s.numbers.push_back(h ^ k * 0x9e3779b9);
    u64 letters = 8 + (h >> 12) % 57;
    s.label.reserve(letters);
    for (u64 k = 0; k < letters; k++) s.label.push_back(char('a' + (h + k & 15)));
    s.left = {h, h ^ step};
    s.right = {h + 1, step};
    return s;
}

u64 digest(const Slot& s) {
    size_t n = s.numbers.size(), size = s.label.size();
    u64 numbers = s.numbers[0] ^ s.numbers[n / 2] ^ s.numbers[n - 1] ^ n;
    u64 letters = size ^ u64(s.label[0]) << 8 ^ u64(s.label[size - 1]) << 16;
    return numbers + letters + (s.left[0] ^ s.left[1] ^ s.right[0] ^ s.right[1]);
}

u64 churn(u64 steps) {
    std::vector<Slot> ring;
    for (u64 i = 0; i < 256; i++) ring.push_back(make_slot(i));
    u64 sum = start;
    for (u64 i = 0; i < steps; i++) {
        sum = fold(sum, digest(ring[i % 256]));
        ring[i % 256] = make_slot(i + 256);
    }
    for (const Slot& s : ring) sum = fold(sum, digest(s));
    return sum;
}
