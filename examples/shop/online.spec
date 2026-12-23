# The shop as a server. Requests that change the shop are posted to / with one
# line as their body, as in "order,1,7,2". These only look:
#   GET /customer/ID     what money a customer has
#   GET /product/ID      how many units of a product are left

use std.net.http

def open_shop() -> Shop:
    return Shop([], [], [], 0)

def plain(status: int, body: bytes) -> http.Response:
    return http.Response(status, http.Plain, body)

# The number that follows a prefix in a path, or -1.
def id_in(path: bytes, prefix: bytes) -> int:
    rest = path[len(prefix):]
    return strconv.number(rest) if path[:len(prefix)] == prefix and strconv.is_number(rest) else -1

def look(shop: Shop, r: http.Request) -> http.Response:
    customer = id_in(r.path, "/customer/")
    if customer >= 0 and map.has(shop.money, customer):
        return plain(200, strconv.int_text(map.get(shop.money, customer, 0)))
    product = id_in(r.path, "/product/")
    if product >= 0 and map.has(shop.shelves, product):
        return plain(200, strconv.int_text(stock.left(stock.product(shop.shelves, product))))
    return plain(404, "not found")

def act(shop: Shop, r: http.Request) -> http.Step[Shop]:
    if r.method != "POST" or r.path != "/": return http.Step(shop, plain(404, "not found"))
    now = perform(shop, request(r.body))
    return http.Step(now.shop, plain(409 if now.answer is Refused else 200, answer_text(now.answer)))

service online = http.Server(open_shop, look, act)

# Whatever is sent, and however often the server starts again.
law online_books_agree(log: list[http.Request]):
    check sound(online_after(log))
