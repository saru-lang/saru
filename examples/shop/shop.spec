# A shop: customers with money, products in stock, orders and refunds.
#
# The program reads one request a line and answers each with one line:
#   customer,ID,MONEY                        a new customer who pays in MONEY
#   product,ID,PRICE,COUNT                   a new product with COUNT units
#   order,CUSTOMER,PRODUCT,COUNT[,PRODUCT,COUNT...]
#   refund,ORDER                             orders are numbered from 0

use std.map
use std.strconv
use std.strings
use stock

const LIMIT = 1000000

type Order(customer: int, items: list[stock.Item], total: int, refunded: bool)

# till is the money that the shop has earned.
type Shop(money: map.Table[int, int], shelves: stock.Shelves, orders: list[Order], till: int)

type Answer = Welcome | Stocked | Sold(order: int, total: int) | Refunded(total: int) | Refused(why: bytes)

type Outcome(shop: Shop, answer: Answer)

def refuse(shop: Shop, why: bytes) -> Outcome:
    return Outcome(shop, Refused(why))

def pay(money: map.Table[int, int], customer: int, amount: int) -> map.Table[int, int]:
    return map.put(money, customer, map.get(money, customer, 0) + amount)

def add_customer(shop: Shop, id: int, money: int) -> Outcome:
    if map.has(shop.money, id): return refuse(shop, "customer exists")
    if len(shop.money) >= LIMIT: return refuse(shop, "too many customers")
    return Outcome(shop.with(money = map.put(shop.money, id, money)), Welcome)

def add_product(shop: Shop, id: int, price: int, count: int) -> Outcome:
    if map.has(shop.shelves, id): return refuse(shop, "product exists")
    return Outcome(shop.with(shelves = map.put(shop.shelves, id, stock.Product(price, count, 0))), Stocked)

def order(shop: Shop, customer: int, items: list[stock.Item]) -> Outcome:
    total = stock.cost(shop.shelves, items)
    if not map.has(shop.money, customer): return refuse(shop, "unknown customer")
    if not all(map.has(shop.shelves, i.product) for i in items): return refuse(shop, "unknown product")
    if not stock.available(shop.shelves, items): return refuse(shop, "not enough in stock")
    if total > map.get(shop.money, customer, 0): return refuse(shop, "not enough money")
    after = shop.with(
        money = pay(shop.money, customer, -total),
        shelves = stock.sell(shop.shelves, items),
        orders = shop.orders + [Order(customer, items, total, False)],
        till = shop.till + total)
    return Outcome(after, Sold(len(shop.orders), total))

def refund(shop: Shop, id: int) -> Outcome:
    if not 0 <= id < len(shop.orders): return refuse(shop, "unknown order")
    o = shop.orders[id]
    if o.refunded: return refuse(shop, "refunded already")
    after = shop.with(
        money = pay(shop.money, o.customer, o.total),
        shelves = stock.take_back(shop.shelves, o.items),
        orders = set(shop.orders, id, o.with(refunded = True)),
        till = shop.till - o.total)
    return Outcome(after, Refunded(o.total))

# The requests as text.

type Request = NewCustomer(id: int, money: int) | NewProduct(id: int, price: int, count: int)
    | NewOrder(customer: int, items: list[stock.Item]) | NewRefund(order: int) | Unreadable

def amount(s: bytes) -> bool:
    return strconv.is_number(s) and strconv.number(s) <= LIMIT

# The numbers of an order after the customer's come in pairs.
def items_of(ns: list[int]) -> list[stock.Item]:
    return [stock.Item(ns[2 * i + 1], ns[2 * i + 2]) for i in range(len(ns) // 2)]

def request(line: bytes) -> Request:
    parts = strings.split(line, ',')
    if not all(amount(p) for p in parts[1:]): return Unreadable
    word = parts[0]
    ns = [strconv.number(p) for p in parts[1:]]
    if word == "customer" and len(ns) == 2: return NewCustomer(ns[0], ns[1])
    if word == "product" and len(ns) == 3: return NewProduct(ns[0], ns[1], ns[2])
    if word == "order" and 3 <= len(ns) < 1000 and len(ns) % 2 == 1: return NewOrder(ns[0], items_of(ns))
    if word == "refund" and len(ns) == 1: return NewRefund(ns[0])
    return Unreadable

def perform(shop: Shop, r: Request) -> Outcome:
    match r:
        case NewCustomer(id, money): return add_customer(shop, id, money)
        case NewProduct(id, price, count): return add_product(shop, id, price, count)
        case NewOrder(customer, items): return order(shop, customer, items)
        case NewRefund(id): return refund(shop, id)
        case Unreadable: return refuse(shop, "unreadable")

def answer_text(a: Answer) -> bytes:
    match a:
        case Welcome: return "welcome"
        case Stocked: return "stocked"
        case Sold(id, total): return "order " + strconv.int_text(id) + " costs " + strconv.int_text(total)
        case Refunded(total): return "refunded " + strconv.int_text(total)
        case Refused(why): return "refused: " + why

# The shop and all that it said after the first n lines.
type Day(shop: Shop, said: bytes)

def day(lines: list[bytes], n: int) -> Day:
    decreases n
    if n <= 0: return Day(Shop([], [], [], 0), "")
    before = day(lines, n - 1)
    if lines[n - 1] == "": return before
    now = perform(before.shop, request(lines[n - 1]))
    return Day(now.shop, before.said + answer_text(now.answer) + "\n")

spec shop(input: bytes) -> bytes:
    lines = strings.split(input, '\n')
    return day(lines, len(lines)).said

# What is always true.

def worth(shop: Shop) -> int:
    return shop.till + sum(e.value for e in shop.money)

# What the orders that were not refunded cost, and their units of a product.
def earned(orders: list[Order]) -> int:
    return sum(o.total for o in orders if not o.refunded)

def ordered(orders: list[Order], product: int) -> int:
    return sum(stock.wanted(o.items, product) for o in orders if not o.refunded)

# Nobody owes money, nothing is sold that was not supplied, and the till and
# the shelves agree with the orders.
def sound(shop: Shop) -> bool:
    return all(0 <= e.value for e in shop.money)
        and all(0 <= e.value.sold <= e.value.supplied for e in shop.shelves)
        and shop.till == earned(shop.orders)
        and all(e.value.sold == ordered(shop.orders, e.key) for e in shop.shelves)

law books_always_agree(input: bytes):
    lines = strings.split(input, '\n')
    check sound(day(lines, len(lines)).shop)

# Orders and refunds move money and never make or lose any.
law money_is_kept(shop: Shop, r: Request):
    require r is NewOrder or r is NewRefund
    check worth(perform(shop, r).shop) == worth(shop)

law refund_undoes_order(shop: Shop, customer: int, items: list[stock.Item]):
    require order(shop, customer, items).answer is Sold
    after = refund(order(shop, customer, items).shop, len(shop.orders)).shop
    check after.shelves == shop.shelves and after.till == shop.till
    check map.get(after.money, customer, 0) == map.get(shop.money, customer, 0)
