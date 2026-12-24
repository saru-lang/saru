#include <cstdint>
#include <vector>

// Index leads from numbers to places in a list. It is far faster than
// std::unordered_map, which allocates each entry. Linear probing, half full at
// most.
class Index {
  struct Slot {
    int64_t key;
    uint32_t place = none;
  };
  std::vector<Slot> slots = std::vector<Slot>(1024);
  size_t used = 0;
  int shift = 54; // leaves as many bits of a hash as slots need

  Slot &slot(int64_t key) {
    size_t mask = slots.size() - 1, at = key * 0x9E3779B97F4A7C15u >> shift;
    while (slots[at].place != none && slots[at].key != key) at = (at + 1) & mask;
    return slots[at];
  }

public:
  static constexpr uint32_t none = UINT32_MAX;

  uint32_t find(int64_t key) { return slot(key).place; }

  // Tells whether the key is new. If not, it keeps its place.
  bool add(int64_t key, uint32_t place) {
    if (find(key) != none) return false;
    if (++used * 2 > slots.size()) {
      std::vector<Slot> old(slots.size() * 2);
      old.swap(slots);
      shift--;
      for (const Slot &s : old)
        if (s.place != none) slot(s.key) = s;
    }
    slot(key) = {key, place};
    return true;
  }
};
