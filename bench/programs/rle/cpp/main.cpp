#include "../../shared/cpp/io.h"
#include "../../shared/cpp/bits.h"
#include <memory>

int main(int, char **argv) {
  std::string_view s = input(argv);
  if (s.empty()) return 0;
  auto room = std::make_unique_for_overwrite<char[]>(2 * s.size());
  char *out = room.get();
  size_t from = 0;
  auto run = [&](size_t end) {
    size_t n = end - from;
    for (; n > 255; n -= 255) *out++ = static_cast<char>(255), *out++ = s[from];
    *out++ = static_cast<char>(n), *out++ = s[from];
    from = end;
  };
  size_t at = 1;
  for (; at + 64 <= s.size(); at += 64) {
    uint8_t is[64]; // whether another run starts here
    for (size_t k = 0; k < 64; k++) is[k] = s[at + k] != s[at + k - 1];
    for (uint64_t starts = bits(is); starts != 0; starts &= starts - 1) run(at + std::countr_zero(starts));
  }
  for (; at < s.size(); at++)
    if (s[at] != s[at - 1]) run(at);
  run(s.size());
  output({room.get(), static_cast<size_t>(out - room.get())});
}
