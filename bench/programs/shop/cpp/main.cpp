#include "shop.h"
int main(int, char **argv) {
  std::string_view s = input(argv);
  Shop shop;
  shop.out.reserve(s.size());
  for (const char *p = s.data(), *end = p + s.size();;) {
    const char *q = p == end ? nullptr : static_cast<const char *>(memchr(p, '\n', end - p));
    shop.line(p, q ? q : end);
    if (!q) break;
    p = q + 1;
  }
  output(shop.out);
}
