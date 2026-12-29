#pragma once
#include <cstdint>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using Bytes = std::vector<std::uint8_t>;

constexpr u64 start = 0xcbf29ce484222325;

inline u64 mix(u64 x) {
    x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9;
    x = (x ^ x >> 27) * 0x94d049bb133111eb;
    return x ^ x >> 31;
}

inline u64 fold(u64 sum, u64 x) { return (sum ^ x) * 0x100000001b3; }

inline u64 absorb(u64 sum, u64 x) { return mix(fold(sum, x)); }

inline u64 following(u64 x) { return x * 6364136223846793005 + 1442695040888963407; }

inline std::vector<u64> make_words(u64 n) {
    std::vector<u64> out;
    out.reserve(n);
    for (u64 i = 0; i < n; i++) out.push_back(mix(i));
    return out;
}

inline Bytes make_bytes(u64 n) {
    Bytes out;
    out.reserve(n);
    for (u64 i = 0; i < n; i++) out.push_back(std::uint8_t(mix(i)));
    return out;
}

inline std::vector<std::string> make_numbered(const std::string& front, u64 n) {
    std::vector<std::string> out;
    for (u64 i = 0; i < n; i++) out.push_back(front + std::to_string(i));
    return out;
}
