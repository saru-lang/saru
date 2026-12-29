#pragma once
#include <string_view>
#include <unordered_map>

#include "lists.hpp"

using Texts = std::vector<std::string>;

u64 intern(const Texts& names) {
    std::unordered_map<std::string_view, std::uint32_t> ids;
    ids.reserve(names.size());
    u64 sum = 0;
    for (const auto& name : names) sum += ids.try_emplace(name, ids.size()).first->second;
    return fold(sum, ids.size());
}

u64 look_up(const std::unordered_map<u64, u64>& m, u64 n) {
    u64 sum = 0;
    for (u64 i = 0; i < n; i++)
        if (auto at = m.find(i); at != m.end()) sum += at->second;
    return sum;
}

std::unordered_map<u64, u64> make_map(u64 n) {
    std::unordered_map<u64, u64> m;
    for (u64 i = 0; i < n; i++) m[i] = mix(i);
    return m;
}

u64 insert(const Texts& names) {
    std::unordered_map<std::string_view, u64> m;
    m.reserve(names.size());
    for (size_t i = 0; i < names.size(); i++) m[names[i]] = i;
    u64 sum = fold(m.size(), names[0].size());
    for (const auto& name : names) {
        for (unsigned char c : name) sum = fold(sum, c);
        sum = absorb(absorb(sum, name.size()), m[name]);
    }
    for (size_t i = 0; i < names.size(); i += 8) sum = absorb(sum, m[names[i]] ^ i);
    return sum;
}

u64 count_words(u64 n) {
    Texts words;
    for (int i = 0; i < 256; i++) words.push_back("word" + std::to_string(i + 100));
    std::unordered_map<std::string_view, u64> counts;
    for (u64 i = 0; i < n; i++) counts[words[i * 7 & 255]]++;
    return counts.size() ^ counts[words[3]];
}

u64 fill(u64 times) {
    u64 sum = 0;
    for (u64 p = 0; p < times; p++) {
        std::unordered_map<u64, u64> m;
        for (u64 i = 0; i < 4096; i++) m[(i + p) * 2654435761] = i;
        sum += m.size() + m[(p + 5) * 2654435761];
    }
    return sum;
}

u64 mixed(u64 n) {
    std::vector<u64> keys;
    keys.reserve(n);
    u64 x = 3;
    for (u64 i = 0; i < n; i++) {
        x = following(x);
        keys.push_back(x | 1);
    }
    std::unordered_map<u64, u64> m;
    for (u64 i = 0; i < n; i++) m[keys[i]] = i;
    u64 sum = start;
    for (u64 i = 0; i < 2 * n; i++) {
        auto at = m.find(keys[i * 7 % n] ^ (i % 2 == 1 ? 2 : 0));
        sum = fold(sum, at == m.end() ? 0 : at->second + 1);
    }
    return sum;
}

u64 group(const Texts& names, u64 n) {
    std::unordered_map<std::string_view, std::vector<u64>> m;
    for (u64 i = 0; i < n; i++) {
        auto& xs = m[names[mix(i) % names.size()]];
        u64 x = mix(i + 0x9e3779b9);
        xs.push_back(x);
        if (i % 8 == 0) xs[0] += x;
    }
    u64 sum = start;
    for (size_t i = 0; i < names.size(); i++) {
        auto at = m.find(names[i]);
        if (at == m.end()) continue;
        auto& xs = at->second;
        std::ranges::sort(xs);
        u64 last = xs.back() ^ total(xs);
        sum = fold(sum, i ^ fold(fold(fold(xs.size(), xs[0]), xs[xs.size() / 2]), last));
    }
    return sum;
}

Texts make_symbols(u64 n) {
    Texts out;
    for (u64 i = 0; i < n; i++) {
        u64 h = mix(i + 777);
        std::string name = "sym_" + std::to_string(i);
        if (h % 8 > 0) name += '_';
        for (u64 k = 0; k < h % 8; k++) name += char('a' + (h >> k * 4 & 15));
        out.push_back(name);
    }
    return out;
}
