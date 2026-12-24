#include "../../shared/cpp/io.h"
#include <functional>
#include <limits>
#include <queue>

struct Road { uint32_t to, length; };
// A place and how far it is, in one number, the nearest smallest. To compare two
// takes no branch that could be guessed wrong.
using Stop = uint64_t;
constexpr Stop stop(int64_t far, uint32_t place) { return static_cast<Stop>(far) << 24 | place; }
constexpr int64_t roads = 4, unknown = std::numeric_limits<int64_t>::max();

int main(int, char **argv) {
  const int64_t n = number(argv);
  std::vector<Road> net;
  net.reserve(n * roads);
  uint64_t x = 1;
  for (int64_t i = 0; i < n * roads; i++) {
    x = following(x);
    net.push_back({static_cast<uint32_t>((x >> 32) % n), static_cast<uint32_t>((x >> 20) % 1000 + 1)});
  }
  std::vector<int64_t> far(n, unknown);
  far[0] = 0;
  std::priority_queue<Stop, std::vector<Stop>, std::greater<>> queue;
  queue.push(stop(0, 0));
  while (!queue.empty()) {
    const Stop first = queue.top();
    queue.pop();
    const int64_t known = first >> 24, place = first & 0xffffff;
    if (known != far[place]) continue;
    for (int64_t k = place * roads; k < place * roads + roads; k++) {
      int64_t d = known + net[k].length;
      if (d < far[net[k].to]) {
        far[net[k].to] = d;
        queue.push(stop(d, net[k].to));
      }
    }
  }
  int64_t sum = 0;
  for (int64_t d : far)
    if (d != unknown) sum += d;
  answer(sum);
}
