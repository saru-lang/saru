#include "../../shared/cpp/io.h"
#include <cmath>
#include <span>

static double cell(int64_t i, int64_t j) { return 1.0 / ((i + j) * (i + j + 1) / 2 + i + 1); }

template <bool turned> static void multiply(std::span<const double> v, std::span<double> out) {
  const int64_t n = v.size();
  for (int64_t i = 0; i < n; i++) {
    double s = 0;
    for (int64_t j = 0; j < n; j++) s += (turned ? cell(j, i) : cell(i, j)) * v[j];
    out[i] = s;
  }
}

int main(int, char **argv) {
  const size_t n = number(argv);
  std::vector<double> u(n, 1.0), v(n), half(n);
  for (int k = 0; k < 10; k++) {
    multiply<false>(u, half);
    multiply<true>(half, v);
    multiply<false>(v, half);
    multiply<true>(half, u);
  }
  double uv = 0, vv = 0;
  for (size_t i = 0; i < n; i++) {
    uv += u[i] * v[i];
    vv += v[i] * v[i];
  }
  answer(static_cast<int64_t>(std::sqrt(uv / vv) * 1e9));
}
