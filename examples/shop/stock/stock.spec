# Products on the shelves, and what an order does to them.

use std.map

# Of the units supplied, those sold are gone and the rest can be bought.
type Product(price: int, supplied: int, sold: int)
type Shelves = map.Table[int, Product]

type Item(product: int, count: int)

def left(p: Product) -> int:
    return p.supplied - p.sold

def product(shelves: Shelves, id: int) -> Product:
    return map.get(shelves, id, Product(0, 0, 0))

# How many units of one product the items ask for together.
def wanted(items: list[Item], id: int) -> int:
    return sum(i.count for i in items if i.product == id)

def available(shelves: Shelves, items: list[Item]) -> bool:
    return all(wanted(items, i.product) <= left(product(shelves, i.product)) for i in items)

def cost(shelves: Shelves, items: list[Item]) -> int:
    return sum(product(shelves, i.product).price * i.count for i in items)

def sell(shelves: Shelves, items: list[Item]) -> Shelves:
    return [e.with(value = e.value.with(sold = e.value.sold + wanted(items, e.key))) for e in shelves]

def take_back(shelves: Shelves, items: list[Item]) -> Shelves:
    return [e.with(value = e.value.with(sold = e.value.sold - wanted(items, e.key))) for e in shelves]

law taking_back_undoes_selling(shelves: Shelves, items: list[Item]):
    check take_back(sell(shelves, items), items) == shelves

# Selling what is available never leaves less than nothing.
law never_oversold(shelves: Shelves, items: list[Item]):
    require map.unique(shelves) and all(0 <= left(e.value) for e in shelves)
    require available(shelves, items)
    check all(0 <= left(e.value) for e in sell(shelves, items))
