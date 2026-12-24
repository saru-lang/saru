#include <bit>
#include <cstdint>
#include <cstring>

// Gives a bit for each of 64 bytes that are 0 or 1, the first one lowest. To
// go through the bits that are set takes one branch for each of them, where
// asking every byte is guessed wrong at each change.
inline uint64_t bits(const uint8_t *is) {
  uint64_t all = 0;
  for (int k = 0; k < 8; k++) {
    uint64_t x;
    memcpy(&x, is + 8 * k, 8);
    all |= (x * 0x0102040810204080u >> 56) << 8 * k;
  }
  return all;
}
