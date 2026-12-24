#include "../../shared/cpp/io.h"

// Linear probing, half full at most. An entry that goes leaves no mark: those
// behind it that can move closer to their place do.
class Table {
  // No key of this program is free, which spares each slot a mark.
  static constexpr int64_t free = INT64_MIN;
  struct Slot { int64_t key = free, value; };
  std::vector<Slot> slots = std::vector<Slot>(16);
  size_t used = 0;

  static size_t hash(int64_t key) {
    return key * 0x9E3779B97F4A7C15u >> 32;
  }
  size_t mask() const { return slots.size() - 1; }
  size_t place(int64_t key) const {
    size_t at = hash(key) & mask();
    while (slots[at].key != free && slots[at].key != key) at = (at + 1) & mask();
    return at;
  }

public:
  size_t size() const { return used; }
  const int64_t *find(int64_t key) const {
    const Slot &s = slots[place(key)];
    return s.key != free ? &s.value : nullptr;
  }
  void put(int64_t key, int64_t value) {
    size_t at = place(key);
    if (slots[at].key == free && ++used * 2 > slots.size()) {
      std::vector<Slot> old(slots.size() * 2);
      old.swap(slots);
      for (const Slot &s : old)
        if (s.key != free) slots[place(s.key)] = s;
      at = place(key);
    }
    slots[at] = {key, value};
  }
  void remove(int64_t key) {
    size_t hole = place(key);
    if (slots[hole].key == free) return;
    used--;
    for (size_t at = (hole + 1) & mask(); slots[at].key != free; at = (at + 1) & mask()) {
      if (((at - hash(slots[at].key)) & mask()) < ((at - hole) & mask())) continue;
      slots[hole] = slots[at];
      hole = at;
    }
    slots[hole].key = free;
  }
};

int main(int, char **argv) {
  const int64_t n = number(argv);
  Table m;
  uint64_t x = 1;
  int64_t found = 0;
  for (int64_t i = 0; i < n; i++) {
    x = following(x);
    int64_t key = (x >> 32) % 0x100000 * 977;
    uint64_t what = x >> 56 & 7;
    if (what < 4) {
      if (const int64_t *value = m.find(key)) found += *value;
    } else if (what < 7) {
      m.put(key, i);
    } else {
      m.remove(key);
    }
  }
  answer(found + m.size());
}
