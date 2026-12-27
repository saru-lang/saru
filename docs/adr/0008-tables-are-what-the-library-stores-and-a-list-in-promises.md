# Tables are what the library stores, and a list in promises

`Map` and `Set` need no `use` line. `std/builtin/map` and `std/builtin/set` declare both, as `std/builtin/string` declares `string` in [0007](0007-a-string-is-a-record-of-the-library.md), and the language gives them their names, a way to write them down, `in`, `len` and loops. `pkg/kernel` is unchanged, and `pkg/verify` knows nothing of tables.

To promises, a `Map` is still the list of its entries, and a `Set` the list of its values. A record with an invariant, as `string` is one, would be a type of its own there, but the prover would then see each list through a field, and what it knows of tables without a step rests on seeing the list itself. So a method in promises is found by the type of the elements: a list of `Map.Entry` is a `Map`, and `m.getOr(k, 0)`, `m.put(k, v)`, `m.remove(k)` and `k in m` are the functions of that module with these names. `put` and `remove` give the table as it is then, where code changes it. In `x in m`, the type of `x` tells a key from an entry, for no key is an entry of its own table.

## One name for each

- `Map` and `Set` are names of the language, which nothing else can have. `map.Map` and `set.Set` are refused with a message.
- What only proofs and promises name goes by the type, as [0009](0009-what-a-type-of-the-language-can-do-is-in-its-home.md) has it for all of them: the laws, `Map.Entry`, `Map.isUnique`. `std::container` keeps what a program has to ask for.
- `saru fmt` writes the old names anew.

## Keys with an invariant

What a function promises may rest on the invariants of its parameters, so whoever uses the promise has to know that these hold. Code knows it of the values at hand, but not of every element of a list. A `string` has an invariant, and so the loop over a `List[string]` that puts each in a `Map` was not proved, where the one over `bytes` was.

For a parameter whose type is a type parameter without an interface, the condition is left out. The promise was proved for every type at once, with nothing known of the value, so it holds for each one. Another way was to say of each list in code that all its elements keep their invariant. That is one more fact about all elements in every claim, and laws, which speak of all values that can be written down, would still not have it.

## Braces

A block has a colon and an indent, so no expression began with `{` before. The colon behind the first element says that it is a `Map`. `{}` could be either, so it is refused. In a text with values, `{{` still stands for one `{`.

There is no form with `for`, as lists have one. It would have to say what a key does that comes twice.

## A key that is there twice

A literal requires that no key is there twice. The checker refuses two keys that are written alike. For others, as in `{a: 1, b: 2}`, `a != b` has to be proved, as a divisor has to be proved to be above 0. Where the program cannot know it, `put` says which value counts.

So a literal is the list of what is written, in code and in promises, and nothing is left to compute. The other meaning, one `put` after the other, was tried. Then `n in {1, 2, 3}` was not proved to mean `n == 1 or n == 2 or n == 3`, because the prover had to follow three calls to find the list.

## Loops

`for k, v in m` and `for x in s` go in the order in which the keys were first put, but `remove` puts the last one in the place of the one that goes. An invariant has to speak of the part that is done, as `m[:i]`, so both can have the place ahead, as in `for i, k, v in m`. One name alone is refused for a `Map`, because it could be a key or an entry.

## Equality

Two tables are equal only with the same entries in the same order. A loop shows the order, so otherwise a function could give different results for equal values. `m.isSame(b)` compares the entries alone.
