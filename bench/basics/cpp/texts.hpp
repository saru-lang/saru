#pragma once
#include <algorithm>
#include <bit>
#include <charconv>
#include <cstdlib>
#include <string_view>

#include "base.hpp"

std::vector<std::string_view> lines_of(std::string_view s) {
    std::vector<std::string_view> out;
    while (!s.empty()) {
        size_t end = std::min(s.find('\n'), s.size());
        out.push_back(s.substr(0, end));
        s.remove_prefix(std::min(end + 1, s.size()));
    }
    return out;
}

u64 lines(const std::string& s) {
    std::vector<u64> sizes;
    for (std::string_view line : lines_of(s)) sizes.push_back(line.size());
    u64 sum = sizes.size();
    for (u64 n : sizes) sum = fold(sum, n);
    return sum;
}

std::string make_text(u64 n) {
    std::string out;
    u64 x = 12345, left = 0;
    for (u64 i = 0; i < n; i++) {
        x = following(x);
        if (left == 0) {
            out.push_back('\n');
            left = 20 + (x >> 58);
        } else {
            out.push_back(char('a' + (x >> 60)));
            left--;
        }
    }
    return out;
}

u64 written(const std::vector<u64>& xs) {
    u64 sum = 0;
    for (u64 x : xs) {
        std::string s = std::to_string(x);
        sum = fold(sum, s.size());
        sum = fold(sum, u64(s.front()) + u64(s.back()));
    }
    return sum;
}

u64 read(const std::vector<std::string>& texts) {
    u64 sum = 0;
    for (const std::string& s : texts) {
        u64 x = 0;
        std::from_chars(s.data(), s.data() + s.size(), x);
        sum += x;
    }
    return sum;
}

std::vector<std::string> make_decimals(u64 n) {
    std::vector<u64> powers{1};
    for (int i = 0; i < 19; i++) powers.push_back(powers.back() * 10);
    std::vector<std::string> out;
    for (u64 i = 0; i < n; i++) {
        u64 size = mix(i ^ 0x9e3779b97f4a7c15) % 19, least = powers[size];
        out.push_back(std::to_string(least + mix(i) % (powers[size + 1] - least)));
    }
    return out;
}

u64 push_text(u64 n) {
    std::string s;
    u64 sum = 0;
    for (u64 i = 0; i < n; i++) {
        s += "abcdefgh";
        if (s.size() == 4096) {
            sum += u64(s[i & 4095]);
            s.clear();
        }
    }
    return sum ^ s.size();
}

std::string join(const std::vector<std::string>& parts, std::string_view gap) {
    std::string out;
    for (size_t i = 0; i < parts.size(); i++) {
        if (i > 0) out += gap;
        out += parts[i];
    }
    return out;
}

u64 join_all(u64 n) {
    auto parts = make_numbered("part", 8), gaps = make_numbered(",", 64);
    u64 sum = start;
    for (u64 i = 0; i < n; i++) {
        std::string s = join(parts, gaps[i & 63]);
        sum = fold(sum, s.size() ^ i);
        for (unsigned char c : s) sum = fold(sum, c);
    }
    return sum;
}

const std::vector<std::string_view> needles{"struct", "enum",   "trait",  "service", "layer",    "impl",  "const", "namespace",
                                            "match",  "while",  "return", "break",   "continue", "fails", "needs", "provide"};

struct Places {
    u64 count = 0, sum = 0;
};

Places places(std::string_view s, size_t words) {
    Places p;
    for (size_t id = 0; id < words; id++) {
        size_t at = s.find(needles[id]);
        while (at != s.npos) {
            p.count++;
            p.sum += mix(u64(at) << 8 | id);
            at = s.find(needles[id], at + needles[id].size());
        }
    }
    return p;
}

u64 find(const std::string& s) {
    Places few = places(s, 8), many = places(s, 16);
    return fold(fold(fold(fold(start, few.count), few.sum), many.count), many.sum);
}

std::string make_source(u64 n) {
    std::string out;
    u64 x = 0xfeedfacecafebeef, column = 0;
    while (out.size() < n) {
        x = following(x);
        u64 r = x >> 32, kind = r % 128;
        if (kind < 16) out += needles[kind];
        else if (kind < 40) (out += "alpha_") += char('0' + (r & 7));
        else if (kind < 64) (out += "value_x") += char('a' + (r >> 3 & 7));
        else out += kind < 88 ? "node_id" : kind < 104 ? "compute_hash" : kind < 116 ? "u64" : "0x1a2b";
        column = (column + 1) % 10;
        out += column == 0 ? '\n' : ' ';
    }
    out.resize(n);
    return out;
}

// The library of C++ has nothing that says whether bytes are valid UTF-8.
bool is_utf8(const Bytes& s) {
    for (size_t i = 0; i < s.size();) {
        std::uint8_t c = s[i];
        if (c < 0x80) {
            i++;
            continue;
        }
        size_t more = c >= 0xc2 && c < 0xe0 ? 1 : c >= 0xe0 && c < 0xf0 ? 2 : c >= 0xf0 && c < 0xf5 ? 3 : 0;
        if (more == 0 || s.size() - i <= more) return false;
        std::uint8_t least = c == 0xe0 ? 0xa0 : c == 0xf0 ? 0x90 : 0x80, most = c == 0xed ? 0x9f : c == 0xf4 ? 0x8f : 0xbf;
        if (s[i + 1] < least || s[i + 1] > most) return false;
        for (size_t k = 2; k <= more; k++)
            if ((s[i + k] & 0xc0) != 0x80) return false;
        i += more + 1;
    }
    return true;
}

u64 valid(const Bytes& s, const std::vector<Bytes>& invalid) {
    u64 size = is_utf8(s) ? s.size() : 0, found = 0;
    for (size_t i = 0; i < invalid.size(); i++)
        if (!is_utf8(invalid[i])) found |= u64{1} << i;
    return fold(fold(start, size), found);
}

Bytes make_utf8(u64 n) {
    Bytes out;
    u64 x = 0x3141592653589793;
    while (out.size() + 16 <= n) {
        x = following(x);
        u64 r = x >> 32;
        std::uint8_t low = r & 31, next = r >> 5 & 31;
        for (u64 k = 0; k < 12; k++) out.push_back('a' + (r + k * 5) % 26);
        if (r % 3 == 0) out.insert(out.end(), {0xc3, std::uint8_t(0xa0 + low), 0xc3, std::uint8_t(0xa0 + next)});
        else if (r % 3 == 1) out.insert(out.end(), {0xe4, 0xb8, std::uint8_t(0x80 + low), ' '});
        else out.insert(out.end(), {0xf0, 0x9f, 0x98, std::uint8_t(0x80 + low)});
    }
    out.resize(n, ' ');
    return out;
}

std::vector<Bytes> make_invalid() {
    std::vector<Bytes> tails{{0x80}, {0xc0, 0xaf}, {0xe0, 0x80, 0xaf}, {0xed, 0xa0, 0x80}, {0xf4, 0x90, 0x80, 0x80}, {0xc3}, {0xf0, 0x9f, 0x98}, {0xff}};
    std::string_view front = "ok_prefix_";
    for (Bytes& tail : tails) tail.insert(tail.begin(), front.begin(), front.end());
    return tails;
}

// Apple's library reads no floats with std::from_chars yet.
u64 floats(const std::vector<double>& xs) {
    char s[64];
    u64 sum = start;
    for (double x : xs) {
        *std::to_chars(s, s + sizeof s - 1, x).ptr = 0;
        sum = fold(sum, std::bit_cast<u64>(std::strtod(s, nullptr)));
    }
    return sum;
}

std::vector<double> make_floats(u64 n) {
    constexpr double scales[]{10, 100, 1000, 10000};
    std::vector<double> out;
    for (u64 i = 0; i < n; i++) {
        u64 h = mix(i + 0x9e3779b97f4a7c15), sign = h >> 63 << 63, parts = h & 0xfffffffffffff;
        double x = i % 4 == 0   ? double(h % 1000001)
                   : i % 4 == 1 ? double(h % 100000000) / scales[h >> 28 & 3]
                                : std::bit_cast<double>(((i % 4 == 2 ? 980 + (h >> 52) % 41 : 1040 + (h >> 52) % 51) << 52) | parts);
        out.push_back(sign ? -x : x);
    }
    return out;
}
