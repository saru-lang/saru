#include "../../shared/cpp/io.h"
#include <functional>
#include <limits>
#include <queue>

struct Road { uint32_t to, length; };
struct Stop {
  int64_t far, place;
  // Compared as one number, which takes no branch that could be guessed wrong.
  unsigned __int128 rank() const { return static_cast<unsigned __int128>(far) << 64 | place; }
  bool operator>(const Stop &b) const { return rank() > b.rank(); }
};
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
  queue.push({0, 0});
  while (!queue.empty()) {
    Stop stop = queue.top();
    queue.pop();
    if (stop.far != far[stop.place]) continue;
    for (int64_t k = stop.place * roads; k < stop.place * roads + roads; k++) {
      int64_t d = stop.far + net[k].length;
      if (d < far[net[k].to]) {
        far[net[k].to] = d;
        queue.push({d, net[k].to});
      }
    }
  }
  int64_t sum = 0;
  for (int64_t d : far)
    if (d != unknown) sum += d;
  answer(sum);
}
