#include "../../shared/cpp/io.h"
// An open-addressing table of indexes into the list of words.
struct Entry { uint64_t hash; uint32_t at, len; int64_t count; };
int main(int, char **argv) {
  std::string_view s = input(argv);
  std::string keys;
  std::vector<Entry> entries;
  std::vector<uint32_t> table(1024, 0);
  char word[1 << 16];
  std::string longer;
  for (size_t i = 0; i < s.size();) {
    uint8_t c = s[i] | 32;
    if (c < 'a' || c > 'z') { i++; continue; }
    size_t from = i;
    uint64_t h = 0;
    do {
      h = (h ^ c) * 0x9E3779B97F4A7C15u;
      if (i - from < sizeof word) word[i - from] = c;
      i++;
    } while (i < s.size() && (c = s[i] | 32, c >= 'a' && c <= 'z'));
    size_t n = i - from;
    const char *w = word;
    if (n > sizeof word) {
      longer.assign(s.substr(from, n));
      for (char &x : longer) x |= 32;
      w = longer.data();
    }
    h ^= h >> 32;
    size_t mask = table.size() - 1, at = h & mask;
    for (;; at = (at + 1) & mask) {
      if (table[at] == 0) {
        entries.push_back({h, static_cast<uint32_t>(keys.size()), static_cast<uint32_t>(n), 1});
        keys.append(w, n);
        table[at] = entries.size();
        break;
      }
      Entry &e = entries[table[at] - 1];
      if (e.hash == h && e.len == n && memcmp(keys.data() + e.at, w, n) == 0) { e.count++; break; }
    }
    if (entries.size() * 2 > table.size()) {
      table.assign(table.size() * 2, 0);
      mask = table.size() - 1;
      for (size_t k = 0; k < entries.size(); k++) {
        size_t p = entries[k].hash & mask;
        while (table[p]) p = (p + 1) & mask;
        table[p] = k + 1;
      }
    }
  }
  std::string out;
  for (const Entry &e : entries) {
    out.append(keys, e.at, e.len);
    out += ' ';
    append(out, e.count);
    out += '\n';
  }
  output(out);
}
