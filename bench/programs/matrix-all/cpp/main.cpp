#include <atomic>
#include <thread>
#include "../../shared/cpp/io.h"
// The right matrix is laid out in strips of WIDE columns. A strip fits the
// nearest cache, and the sums of ROWS rows for it fit the registers.
constexpr size_t N = 1024, ROWS = 4, WIDE = 8;

static int64_t small(double x) {
  int64_t n = static_cast<int64_t>(x);
  return n > 0 ? n % 65536 : 0;
}

static int64_t times(const double *left, const double *strip) {
  double sums[ROWS][WIDE] = {};
  for (size_t k = 0; k < N; k++)
    for (size_t r = 0; r < ROWS; r++)
      for (size_t w = 0; w < WIDE; w++) sums[r][w] += left[r * N + k] * strip[k * WIDE + w];
  int64_t total = 0;
  for (auto &row : sums)
    for (double x : row) total += small(x);
  return total;
}

int main(int, char **argv) {
  std::string_view s = input(argv);
  if (s.size() != 2 * N * N) return 3;
  auto cell = [&](size_t at) { return static_cast<uint8_t>(s[at]) * 0.0625; };
  std::vector<double> left(N * N), right(N * N);
  for (size_t i = 0; i < N * N; i++) left[i] = cell(i);
  for (size_t j = 0; j < N; j += WIDE)
    for (size_t k = 0; k < N; k++)
      for (size_t w = 0; w < WIDE; w++) right[j * N + k * WIDE + w] = cell(N * N + k * N + j + w);
  std::atomic<size_t> next = 0;
  std::atomic<int64_t> total = 0;
  auto work = [&] {
    int64_t sum = 0;
    for (size_t j; (j = next.fetch_add(WIDE)) < N;)
      for (size_t i = 0; i < N; i += ROWS) sum += times(&left[i * N], &right[j * N]);
    total += sum;
  };
  std::vector<std::thread> crew(std::thread::hardware_concurrency() - 1);
  for (auto &t : crew) t = std::thread(work);
  work();
  for (auto &t : crew) t.join();
  answer(total);
}
