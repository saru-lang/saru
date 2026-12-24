#include "../../shared/cpp/io.h"
#include <algorithm>

int main(int, char **argv) {
  std::vector<int64_t> xs;
  uint64_t x = 1;
  for (int64_t n = number(argv); n > 0; n--) {
    x = following(x);
    xs.push_back(x >> 24);
  }
  std::sort(xs.begin(), xs.end());
  uint64_t h = 0;
  for (int64_t x : xs) h = h * 31 + x;
  answer(h >> 1);
}
