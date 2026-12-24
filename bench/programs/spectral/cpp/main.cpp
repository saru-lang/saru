#include "../../shared/cpp/io.h"
#include <cmath>
#include <span>

// The loop over the rows is the inner one, so that several rows are worked out
// at once. Each still adds in the same order.
template <bool turned> static void multiply(std::span<const double> v, std::vector<double> &to) {
  const uint32_t n = v.size();
  double *__restrict out = to.data();
  std::fill(out, out + n, 0.0);
  for (uint32_t j = 0; j < n; j++) {
    const double x = v[j];
    for (uint32_t i = 0; i < n; i++) out[i] += 1.0 / ((i + j) * (i + j + 1) / 2 + (turned ? j : i) + 1) * x;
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
