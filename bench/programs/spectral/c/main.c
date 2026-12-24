#include "../../shared/c/io.h"
#include <math.h>

static double cell(int64_t i, int64_t j) { return 1.0 / ((i + j) * (i + j + 1) / 2 + i + 1); }

static void multiply(int64_t n, const double *restrict v, double *restrict out) {
  for (int64_t i = 0; i < n; i++) {
    double s = 0;
    for (int64_t j = 0; j < n; j++) s += cell(i, j) * v[j];
    out[i] = s;
  }
}

static void multiply_turned(int64_t n, const double *restrict v, double *restrict out) {
  for (int64_t i = 0; i < n; i++) {
    double s = 0;
    for (int64_t j = 0; j < n; j++) s += cell(j, i) * v[j];
    out[i] = s;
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
