#include "../../shared/c/io.h"
#include <math.h>

// The loop over the rows is the inner one, so that several rows are worked out
// at once. Each still adds in the same order.
static void multiply(uint32_t n, const double *restrict v, double *restrict out) {
  for (uint32_t i = 0; i < n; i++) out[i] = 0;
  for (uint32_t j = 0; j < n; j++) {
    double x = v[j];
    for (uint32_t i = 0; i < n; i++) out[i] += 1.0 / ((i + j) * (i + j + 1) / 2 + i + 1) * x;
  }
}

static void multiply_turned(uint32_t n, const double *restrict v, double *restrict out) {
  for (uint32_t i = 0; i < n; i++) out[i] = 0;
  for (uint32_t j = 0; j < n; j++) {
    double x = v[j];
    for (uint32_t i = 0; i < n; i++) out[i] += 1.0 / ((i + j) * (i + j + 1) / 2 + j + 1) * x;
  }
}

int main(int argc, char **argv) {
  int64_t n = number(argv);
  double *u = malloc(n * sizeof *u), *v = malloc(n * sizeof *v), *half = malloc(n * sizeof *half);
  for (int64_t i = 0; i < n; i++) u[i] = 1.0;
  for (int k = 0; k < 10; k++) {
    multiply(n, u, half);
    multiply_turned(n, half, v);
    multiply(n, v, half);
    multiply_turned(n, half, u);
  }
  double uv = 0, vv = 0;
  for (int64_t i = 0; i < n; i++) {
    uv += u[i] * v[i];
    vv += v[i] * v[i];
  }
  answer((int64_t)(sqrt(uv / vv) * 1e9));
}
