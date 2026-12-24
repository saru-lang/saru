#include "../../shared/cpp/io.h"
#include <algorithm>

int main(int, char **argv) {
  const int64_t n = number(argv);
  std::vector<int64_t> xs;
  xs.reserve(n);
  uint64_t x = 1;
  for (int64_t i = 0; i < n; i++) {
    x = following(x);
    xs.push_back(x >> 24);
  }
  std::sort(xs.begin(), xs.end());
  uint64_t h = 0;
  for (int64_t x : xs) h = h * 31 + x;
  answer(h >> 1);
}
