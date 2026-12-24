#include "../../shared/cpp/io.h"
#include <unordered_map>
constexpr int64_t limit = 1000000000000000000;
struct Account { int64_t id, balance; };
int main(int, char **argv) {
  std::string_view s = input(argv);
  std::vector<Account> book;
  std::unordered_map<int64_t, uint32_t> index;
  auto line = [&](const char *p, const char *end) {
    int64_t v[3];
    int n = 0;
    for (;; p++) {
      const char *from = p;
      int64_t x = 0;
      while (p < end && *p >= '0' && *p <= '9') {
        if (p - from == 18) return;
        x = x * 10 + (*p++ - '0');
      }
      if (p == from || n == 3) return;
      v[n++] = x;
      if (p == end) break;
      if (*p != ',') return;
    }
    if (n == 2) {
      if (index.try_emplace(v[0], book.size()).second) book.push_back({v[0], v[1]});
    } else if (n == 3) {
      auto a = index.find(v[0]), b = index.find(v[1]);
      if (a == index.end() || b == index.end() || a == b) return;
      Account &from = book[a->second], &to = book[b->second];
      if (v[2] <= 0 || v[2] > from.balance || to.balance + v[2] > limit) return;
      from.balance -= v[2];
      to.balance += v[2];
    }
  };
  for (const char *p = s.data(), *end = p + s.size();;) {
    const char *q = p == end ? nullptr : static_cast<const char *>(memchr(p, '\n', end - p));
    line(p, q ? q : end);
    if (!q) break;
    p = q + 1;
  }
  std::string out;
  for (const Account &a : book) {
    append(out, a.id);
    out += ',';
    append(out, a.balance);
    out += '\n';
  }
  output(out);
}
