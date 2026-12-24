#include "../../shared/cpp/io.h"
int main(int, char **argv) {
  uint64_t a = 1, b = 0;
  std::string_view s = input(argv);
  // Sums stay below 2^64 for this many bytes, so the remainder can wait.
  for (size_t i = 0; i < s.size();) {
    size_t end = std::min(s.size(), i + 5552);
    for (; i < end; i++) {
      a += static_cast<uint8_t>(s[i]);
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  std::string out;
  append(out, b * 65536 + a);
  output(out);
}
