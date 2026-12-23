#include "io.h"
#include <unordered_map>
constexpr int64_t limit = 1000000;
struct Product { int64_t price, supplied, sold; };
struct Item { uint32_t product, count; };
struct Order { uint32_t customer, from, to; bool refunded; int64_t total; };
int main(int, char **argv) {
  std::string_view s = input(argv);
  std::vector<int64_t> money;
  std::vector<Product> shelves;
  std::unordered_map<int64_t, uint32_t> customers, products;
  std::vector<Item> items; // of all orders, one after the other
  std::vector<Order> orders;
  std::vector<int64_t> ns;
  std::string out;
  auto refuse = [&](std::string_view why) { out += "refused: "; out += why; out += '\n'; };
  auto numbers = [&](const char *p, const char *end) {
    ns.clear();
    while (p < end) {
      const char *from = ++p;
      int64_t x = 0;
      while (p < end && *p >= '0' && *p <= '9') {
        if (p - from == 18) return false;
        x = x * 10 + (*p++ - '0');
      }
      if (p == from || x > limit || (p < end && *p != ',')) return false;
      ns.push_back(x);
    }
    return true;
  };
  auto order = [&] {
    auto c = customers.find(ns[0]);
    if (c == customers.end()) return refuse("unknown customer");
    uint32_t from = items.size();
    auto fail = [&](std::string_view why) { items.resize(from); refuse(why); };
    for (size_t i = 1; i < ns.size(); i += 2) {
      auto p = products.find(ns[i]);
      if (p == products.end()) return fail("unknown product");
      items.push_back({p->second, static_cast<uint32_t>(ns[i + 1])});
    }
    int64_t total = 0;
    for (size_t i = from; i < items.size(); i++) {
      const Product &p = shelves[items[i].product];
      int64_t wanted = 0;
      for (size_t k = from; k < items.size(); k++)
        if (items[k].product == items[i].product) wanted += items[k].count;
      if (wanted > p.supplied - p.sold) return fail("not enough in stock");
      total += p.price * items[i].count;
    }
    if (total > money[c->second]) return fail("not enough money");
    money[c->second] -= total;
    for (size_t i = from; i < items.size(); i++) shelves[items[i].product].sold += items[i].count;
    out += "order ";
    append(out, orders.size());
    out += " costs ";
    append(out, total);
    out += '\n';
    orders.push_back({c->second, from, static_cast<uint32_t>(items.size()), false, total});
  };
  auto line = [&](const char *p, const char *end) {
    if (p == end) return;
    const char *q = p;
    while (q < end && *q != ',') q++;
    std::string_view word(p, q - p);
    if (!numbers(q, end)) return refuse("unreadable");
    if (word == "order" && ns.size() >= 3 && ns.size() < 1000 && ns.size() % 2 == 1) {
      order();
    } else if (word == "refund" && ns.size() == 1) {
      if (ns[0] >= static_cast<int64_t>(orders.size())) return refuse("unknown order");
      Order &o = orders[ns[0]];
      if (o.refunded) return refuse("refunded already");
      money[o.customer] += o.total;
      for (uint32_t i = o.from; i < o.to; i++) shelves[items[i].product].sold -= items[i].count;
      o.refunded = true;
      out += "refunded ";
      append(out, o.total);
      out += '\n';
    } else if (word == "customer" && ns.size() == 2) {
      if (customers.contains(ns[0])) return refuse("customer exists");
      if (money.size() >= limit) return refuse("too many customers");
      customers.emplace(ns[0], money.size());
      money.push_back(ns[1]);
      out += "welcome\n";
    } else if (word == "product" && ns.size() == 3) {
      if (!products.try_emplace(ns[0], shelves.size()).second) return refuse("product exists");
      shelves.push_back({ns[1], ns[2], 0});
      out += "stocked\n";
    } else {
      refuse("unreadable");
    }
  };
  for (const char *p = s.data(), *end = p + s.size();;) {
    const char *q = p == end ? nullptr : static_cast<const char *>(memchr(p, '\n', end - p));
    line(p, q ? q : end);
    if (!q) break;
    p = q + 1;
  }
  output(out);
}
