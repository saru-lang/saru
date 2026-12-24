#include "../../shared/cpp/io.h"
#include "../../shared/cpp/bits.h"

struct Entry { uint64_t hash; uint32_t at, size; int64_t count; };
struct Slot { uint32_t tag, entry; }; // entry counts from 1

constexpr uint64_t small = 0x2020202020202020u;
static bool letter(char c) { return static_cast<uint8_t>((c | 32) - 'a') < 26; }
static uint64_t mix(uint64_t h) { return h *= 0x9E3779B97F4A7C15u, h ^ h >> 32; }

struct Words {
  std::string keys;
  std::vector<Entry> entries;
  std::vector<Slot> slots = std::vector<Slot>(4096); // half full at most

  void add(const char *word, size_t size) {
    uint64_t h = size, part;
    size_t i = 0;
    for (; i + 8 < size; i += 8) {
      memcpy(&part, word + i, 8);
      h = mix(h ^ (part | small));
    }
    part = 0;
    for (size_t k = i; k < size; k++) part = part << 8 | (word[k] | 32);
    h = mix(h ^ part);
    size_t mask = slots.size() - 1, at = h & mask;
    for (; slots[at].entry != 0; at = (at + 1) & mask) {
      if (slots[at].tag != h >> 32) continue;
      Entry &e = entries[slots[at].entry - 1];
      if (e.hash == h && e.size == size && same(keys.data() + e.at, word, size)) {
        e.count++;
        return;
      }
    }
    entries.push_back({h, static_cast<uint32_t>(keys.size()), static_cast<uint32_t>(size), 1});
    for (size_t k = 0; k < size; k++) keys += static_cast<char>(word[k] | 32);
    slots[at] = {static_cast<uint32_t>(h >> 32), static_cast<uint32_t>(entries.size())};
    if (entries.size() * 2 > slots.size()) grow();
  }

  // The hashes of words of the same size are the same only if the words are, as
  // long as they have at most 8 letters.
  static bool same(const char *key, const char *word, size_t size) {
    if (size <= 8) return true;
    for (size_t k = 0; k < size; k++)
      if (key[k] != (word[k] | 32)) return false;
    return true;
  }

  void grow() {
    slots.assign(slots.size() * 2, {});
    size_t mask = slots.size() - 1;
    for (size_t k = 0; k < entries.size(); k++) {
      size_t at = entries[k].hash & mask;
      while (slots[at].entry != 0) at = (at + 1) & mask;
      slots[at] = {static_cast<uint32_t>(entries[k].hash >> 32), static_cast<uint32_t>(k + 1)};
    }
  }
};

int main(int, char **argv) {
  std::string_view s = input(argv);
  Words words;
  size_t i = 0, from = 0;
  uint64_t in = 0; // whether the byte before is a letter
  for (; i + 64 <= s.size(); i += 64) {
    uint8_t is[64];
    for (size_t k = 0; k < 64; k++) is[k] = letter(s[i + k]);
    uint64_t letters = bits(is), edges = letters ^ (letters << 1 | in);
    in = letters >> 63;
    for (; edges != 0; edges &= edges - 1) {
      int k = std::countr_zero(edges);
      if (letters >> k & 1) from = i + k;
      else words.add(&s[from], i + k - from);
    }
  }
  for (; i < s.size(); i++) {
    bool now = letter(s[i]);
    if (now && !in) from = i;
    if (!now && in) words.add(&s[from], i - from);
    in = now;
  }
  if (in) words.add(&s[from], s.size() - from);
  std::string out;
  for (const Entry &e : words.entries) {
    out.append(words.keys, e.at, e.size);
    out += ' ';
    append(out, e.count);
    out += '\n';
  }
  output(out);
}
