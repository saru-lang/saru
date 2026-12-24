# Types, methods and interfaces

## Structs and methods

A type with fields or cases needs no struct: it is stored as it is declared. A struct is for the methods of a type, for what is always true of its values, and for storing them in another way than the type describes. This queue is a list in its promises, in `spec.pavo`:

```python
type Queue = List[int]:
    fn new() -> Queue:
        ensure result == []

    fn len(self) -> int:
        ensure result == len(self)

    fn add(mut self, x: int):
        ensure self == old(self) + [x]

    fn next(mut self) -> int:
        require len(self) > 0
        ensure result == old(self)[0] and self == old(self)[1:]
```

It is stored with the number of values that were taken already, so that taking one moves nothing:

```python
struct Queue:
    items: List[int]
    taken: int

    self = self.items[self.taken:]
    invariant 0 <= self.taken <= len(self.items)

    impl new() -> Queue:
        return Queue([], 0)

    impl len(self) -> int:
        return len(self.items) - self.taken

    impl add(mut self, x: int):
        self.items.push(x)

    impl next(mut self) -> int:
        self.taken += 1
        return self.items[self.taken - 1]
```

- `self = ...` says what the value stands for. Callers reason about that and never about the fields, which only the methods can use.
- `invariant` states what is true of every value outside its methods. It is proved for each method that makes or changes a value and may be used everywhere.
- Without a line `self = ...` the struct has the fields of its type. `private` before a field keeps it to the methods.
- A method without `self` is called on the type, as in `Queue.new()`, or `T.start()` for a type parameter.
- A method that the type in `spec.pavo` does not list is a `fn` of the struct, and other modules cannot call it.

## Any type that keeps some laws

```python
use std.cmp
use std.slices

type Version(major: int, minor: int):
    fn before(self, b: Version) -> bool:        # a method: v.before(w)
        return self.major < b.major or self.major == b.major and self.minor < b.minor

fn newest(versions: List[Version]) -> Version:
    require len(versions) > 0
    return slices.max(versions)
```

`slices.max` takes a list of any type `T` that keeps the laws of `cmp.Ordered`. An `interface` states such laws:

```python
interface Ordered:
    fn before(self, b: Self) -> bool

    law oneWay(self, b: Self):
        ensure not (self.before(b) and b.before(self))
```

A type keeps them if its struct says `implements` and has a proof of each law. `int`, `bool` and `Bytes` implement `cmp.Ordered` already.

```python
struct Version implements cmp.Ordered:
    proof oneWay(self, b: Version):
        pass

    proof leadsOn(self, b: Version, c: Version):
        pass

    proof decides(self, b: Version):
        pass
```

An interface can also have functions with `ensure`, which only code calls, and a `proof` function without a body, which only promises and proofs use. Generic code is proved once, for every type that keeps the laws. There is no inheritance.

## Code for one type among many

A list of numbers written out, as in `keys: view List[u32] = [0x428a2f98, 0x71374491]`, is part of the program, and a view of it takes no time to make.

## Laws for a function

A law can be for a function: `law twiceGrows(n: int) for twice:` has the parameters of `twice` and says something of `twice(n)`. Proofs then use it wherever they meet a call of `twice`. Outside of its module such a function is known by these laws only and is not unfolded, which keeps proofs short. If the function is for any type, as `max[T: cmp.Ordered]` is, the law has the same type parameters.
