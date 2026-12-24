#include <atomic>
#include <thread>
#include "../../shared/cpp/io.h"
constexpr size_t N = 1024;

static int64_t small(double x) {
  int64_t n = static_cast<int64_t>(x);
  return n > 0 ? n % 65536 : 0;
}

int main(int, char **argv) {
  std::string_view s = input(argv);
  if (s.size() != 2 * N * N) return 3;
  std::vector<double> cells(s.size());
  for (size_t i = 0; i < s.size(); i++) cells[i] = static_cast<uint8_t>(s[i]) * 0.0625;
  const double *left = cells.data(), *right = left + N * N;
  std::atomic<size_t> next = 0;
  std::atomic<int64_t> total = 0;
  auto work = [&] {
    std::vector<double> line(N);
    int64_t sum = 0;
    for (size_t i; (i = next.fetch_add(4)) < N;) {
      for (size_t row = i; row < i + 4; row++) {
        std::fill(line.begin(), line.end(), 0.0);
        double *__restrict out = line.data();
        for (size_t k = 0; k < N; k++) {
          double f = left[row * N + k];
          const double *__restrict r = right + k * N;
          for (size_t j = 0; j < N; j++) out[j] += f * r[j];
        }
        for (double x : line) sum += small(x);
      }
    }
    total += sum;
  };
  std::vector<std::thread> crew(std::thread::hardware_concurrency() - 1);
  for (auto &t : crew) t = std::thread(work);
  work();
  for (auto &t : crew) t.join();
  std::string out;
  append(out, total);
  out += '\n';
  output(out);
}
