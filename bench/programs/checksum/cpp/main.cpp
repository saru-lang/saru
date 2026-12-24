#include "../../shared/cpp/io.h"
#include <algorithm>
#include <array>

// The second sum counts each byte as often as there are bytes from it to the end
// of its block, which can be worked out for many bytes at once.
constexpr size_t block = 128;
constexpr auto often = [] {
  std::array<uint8_t, block> n;
  for (size_t i = 0; i < block; i++) n[i] = block - i;
  return n;
}();

int main(int, char **argv) {
  uint64_t a = 1, b = 0;
  std::string_view s = input(argv);
  const uint8_t *p = reinterpret_cast<const uint8_t *>(s.data());
  size_t left = s.size();
  while (left >= block) {
    // The sums of so many blocks fit 32 bits.
    const size_t blocks = std::min<size_t>(left / block, 32);
    uint32_t sum = 0, earlier = 0, own = 0;
    for (size_t k = 0; k < blocks; k++, p += block) {
      earlier += sum;
      for (size_t i = 0; i < block; i++) {
        sum += p[i];
        own += uint32_t{p[i]} * often[i];
      }
    }
    b = (b + a * blocks * block + uint64_t{earlier} * block + own) % 65521;
    a = (a + sum) % 65521;
    left -= blocks * block;
  }
  for (; left > 0; left--) {
    a += *p++;
    b += a;
  }
  std::string out;
  append(out, b % 65521 * 65536 + a % 65521);
  output(out);
}
