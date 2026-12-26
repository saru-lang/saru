# Types of the language are Coded by the library

`json.decode[List[Server]](text)` needs a `List` that implements `json.Coded`. The module of the interface says so, as `impl List[T: Coded] implements Coded:`, and gives the methods and the proof as for any type. The frontend finds these methods by the type at hand. No part of JSON is in the compiler, and nothing is proved anew for each list. Only the standard library can write such an `impl`, so no two packages can give a type different methods.

The kernel has one sort for a `List[int]` and a `Bytes`, because [text is bytes](0001-text-is-bytes.md). The checker tells the two apart, in promises as in code, for a method is found by the type, and the two have different ones. In promises an element of a `Bytes` is an `int`, and the checker marks it: a list of marked numbers is a `Bytes`.

A generic claim is proved once for every `T`, so what it says of the methods of a `List[T]` must hold for each `T` that is ever given. For `u8` it would not, because `List[u8]` is `Bytes`. So an `impl` of `List[T: Coded]` is refused if `u8` is `Coded`, and a `Bytes` is refused where a `List[T: Coded]` is asked for. `u16`, `u32` and `u64` are not `Coded` by themselves, because promises have one type, `int`, for all of them. A type that stands for another one gives a list of it no methods, because promises would use those of the other.

A `map.Map` is left out. The law of `Coded` compares values as they are stored, and two maps with the same entries can be stored in different ways, so it does not hold for them.
