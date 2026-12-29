#pragma once
#include <array>
#include <bit>
#include <cstring>
#include <string_view>
#include <utility>
#include <variant>

#include "base.hpp"

// The library of C++ has neither hex nor JSON, varints or SHA-256.

constexpr char digits[] = "0123456789abcdef";

std::string to_hex(const Bytes& b) {
    std::string out(2 * b.size(), '0');
    for (size_t i = 0; i < b.size(); i++) {
        out[2 * i] = digits[b[i] >> 4];
        out[2 * i + 1] = digits[b[i] & 15];
    }
    return out;
}

u64 encode(const Bytes& b) {
    std::string s = to_hex(b);
    u64 sum = s.size();
    for (size_t i = 0; i < s.size(); i += 97) sum = fold(sum, u64(s[i]));
    return sum;
}

int digit(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }

u64 decode(const std::string& s) {
    Bytes b;
    b.reserve(s.size() / 2);
    for (size_t i = 0; i + 1 < s.size(); i += 2) b.push_back(std::uint8_t(digit(s[i]) << 4 | digit(s[i + 1])));
    u64 sum = b.size();
    for (std::uint8_t c : b) sum += c;
    return sum;
}

struct Number {
    std::string digits;
};

struct Member;

struct Json {
    std::variant<std::nullptr_t, bool, Number, std::string, std::vector<Json>, std::vector<Member>> value;
};

struct Member {
    std::string name;
    Json value;
};

// Reads the same JSON as the program in Rust: no escapes, and few errors are noticed.
struct Parser {
    std::string_view s;
    size_t at = 0;

    void skip() {
        while (at < s.size() && (s[at] == ' ' || s[at] == '\t' || s[at] == '\n' || s[at] == '\r')) at++;
    }

    std::string text() {
        size_t from = ++at;
        while (s.at(at) != '"') at++;
        return std::string(s.substr(from, at++ - from));
    }

    bool goes_on() {
        skip();
        return s.at(at++) == ',';
    }

    Json value() {
        skip();
        switch (s.at(at)) {
        case 'n': at += 4; return {nullptr};
        case 't': at += 4; return {true};
        case 'f': at += 5; return {false};
        case '"': return {text()};
        case '[': {
            std::vector<Json> items;
            at++;
            skip();
            if (s.at(at) == ']') return at++, Json{std::move(items)};
            do items.push_back(value());
            while (goes_on());
            return {std::move(items)};
        }
        case '{': {
            std::vector<Member> members;
            at++;
            skip();
            if (s.at(at) == '}') return at++, Json{std::move(members)};
            do {
                skip();
                std::string name = text();
                skip();
                at++;
                members.push_back({std::move(name), value()});
            } while (goes_on());
            return {std::move(members)};
        }
        }
        size_t from = at;
        while (at < s.size() && (std::isdigit(s[at]) || std::strchr("-+.eE", s[at]))) at++;
        return {Number{std::string(s.substr(from, at - from))}};
    }
};

u64 fold_json(u64 sum, const Json& v) {
    if (std::holds_alternative<std::nullptr_t>(v.value)) return fold(sum, 0x11);
    if (auto b = std::get_if<bool>(&v.value)) return fold(sum, *b ? 0x22 : 0x33);
    if (auto n = std::get_if<Number>(&v.value)) return fold(sum, 0x44 + n->digits.size());
    if (auto s = std::get_if<std::string>(&v.value)) return fold(sum, 0x55 + s->size());
    if (auto items = std::get_if<std::vector<Json>>(&v.value)) {
        sum = fold(sum, 0x66 + items->size());
        for (const Json& item : *items) sum = fold_json(sum, item);
        return sum;
    }
    const auto& members = std::get<std::vector<Member>>(v.value);
    sum = fold(sum, 0x77 + members.size());
    for (const Member& m : members) sum = fold_json(fold(sum, 0x88 + m.name.size()), m.value);
    return sum;
}

u64 parse_json(const std::string& s) { return fold_json(0, Parser{s}.value()); }

std::string make_json(u64 n) {
    std::string out = "[";
    for (u64 i = 0; i < n; i++) {
        if (i > 0) out += ',';
        out += "{\"id\":" + std::to_string(mix(i) % 1000000) + ",\"name\":\"user" + std::to_string(mix(i + 1) % 10000) +
               "\",\"ok\":" + (mix(i + 2) % 2 == 0 ? "true" : "false") + ",\"v\":" + std::to_string(mix(i + 3) % 100000000) + "}";
    }
    return out + "]";
}

struct Record {
    std::uint8_t tag;
    u64 a, b, c;
    std::uint32_t at;
    std::uint8_t size;
};

struct Batch {
    std::vector<Record> records;
    Bytes data;
};

void put_varint(Bytes& out, u64 x) {
    for (; x >= 0x80; x >>= 7) out.push_back(std::uint8_t(x | 0x80));
    out.push_back(std::uint8_t(x));
}

u64 get_varint(const Bytes& s, size_t& at) {
    u64 x = 0;
    for (int shift = 0; shift < 64; shift += 7) {
        std::uint8_t c = s.at(at++);
        x |= u64(c & 0x7f) << shift;
        if (c < 0x80) break;
    }
    return x;
}

u64 wire(const Batch& batch) {
    Bytes out;
    out.reserve(20 * batch.records.size());
    for (const Record& r : batch.records) {
        out.push_back(r.tag);
        put_varint(out, r.a);
        put_varint(out, r.b);
        put_varint(out, r.c);
        put_varint(out, r.size);
        out.insert(out.end(), batch.data.begin() + r.at, batch.data.begin() + r.at + r.size);
    }
    u64 sum = fold(start, out.size());
    size_t at = 0;
    for (size_t i = 0; i < batch.records.size(); i++) {
        u64 tag = out.at(at++), a = get_varint(out, at), b = get_varint(out, at), c = get_varint(out, at), size = get_varint(out, at);
        u64 ends = size > 0 ? out.at(at) ^ u64(out.at(at + size - 1)) << 8 : 0;
        at += size;
        sum = fold(sum, tag ^ a ^ b ^ c ^ size << 16 ^ ends);
    }
    return fold(sum, at);
}

u64 skewed(u64 h) {
    u64 p = h % 100;
    if (p < 50) return h & 0x7f;
    if (p < 75) return 0x80 + (h >> 8 & 0x3f7f);
    if (p < 90) return 0x4000 + (h >> 8 & 0xfffffff);
    return h & 0xffffffffffffff;
}

Batch make_batch(u64 n) {
    Batch out;
    for (u64 i = 0; i < n; i++) {
        u64 h0 = mix(3 * i), h1 = mix(3 * i + 1), h2 = mix(3 * i + 2), size = h0 >> 56 & 15;
        out.records.push_back({std::uint8_t(h0 & 31), skewed(h0), skewed(h1), skewed(h2), std::uint32_t(out.data.size()), std::uint8_t(size)});
        for (u64 k = 0; k < size; k++) out.data.push_back(std::uint8_t(h2 >> (k & 7) * 8 ^ k));
    }
    return out;
}

constexpr std::uint32_t rounds[64]{
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
    0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
    0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
    0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
    0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

void add_block(std::array<std::uint32_t, 8>& state, const std::uint8_t* block) {
    using std::rotr;
    std::uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        std::memcpy(&w[i], block + 4 * i, 4);
        w[i] = std::byteswap(w[i]);
    }
    for (int i = 16; i < 64; i++) {
        std::uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ w[i - 15] >> 3;
        std::uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ w[i - 2] >> 10;
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    auto [a, b, c, d, e, f, g, h] = state;
    for (int i = 0; i < 64; i++) {
        std::uint32_t t1 = h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & g)) + rounds[i] + w[i];
        std::uint32_t t2 = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        h = g, g = f, f = e, e = d + t1, d = c, c = b, b = a, a = t1 + t2;
    }
    std::uint32_t next[]{a, b, c, d, e, f, g, h};
    for (int i = 0; i < 8; i++) state[i] += next[i];
}

u64 hash(const Bytes& data) {
    std::array<std::uint32_t, 8> state{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    size_t whole = data.size() / 64 * 64;
    for (size_t i = 0; i < whole; i += 64) add_block(state, data.data() + i);
    Bytes tail(data.begin() + whole, data.end());
    tail.push_back(0x80);
    while (tail.size() % 64 != 56) tail.push_back(0);
    for (int i = 7; i >= 0; i--) tail.push_back(std::uint8_t(u64(data.size()) * 8 >> 8 * i));
    for (size_t i = 0; i < tail.size(); i += 64) add_block(state, tail.data() + i);
    u64 sum = start;
    for (int i = 0; i < 8; i += 2) sum = fold(sum, std::byteswap(state[i]) | u64(std::byteswap(state[i + 1])) << 32);
    return sum;
}
