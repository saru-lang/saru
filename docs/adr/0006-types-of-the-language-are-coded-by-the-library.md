# Types of the language are Coded by the library

`json.decode[List[Server]](text)` needs a `List` that implements `json.Coded`. The module of the interface says so, as `impl List[T: Coded] implements Coded:`, and gives the methods and the proof as for any type. The frontend finds these methods by the type at hand. No part of JSON is in the compiler, and nothing is proved anew for each list. Only the standard library can write such an `impl`, so no two packages can give a type different methods.

The kernel has one sort for a `List[int]` and `bytes`, because an element of `bytes` is a number in promises. The checker tells the two apart, in promises as in code, for a method is found by the type, and the two have different ones. In promises an element of `bytes` is an `int`, and the checker marks it: a list of marked numbers is `bytes`.

A generic claim is proved once for every `T`, so what it says of the methods of a `List[T]` must hold for each `T` that is ever given. For `u8` it would not, because `List[u8]` is `bytes`. So an `impl` of `List[T: Coded]` is refused if `u8` is `Coded`, and `bytes` are refused where a `List[T: Coded]` is asked for. `u16`, `u32` and `u64` are not `Coded` by themselves, because promises have one type, `int`, for all of them. A type that stands for another one gives a list of it no methods, because promises would use those of the other.

## A Map

To promises, a `Map` is [the list of its entries](0008-tables-are-what-the-library-stores-and-a-list-in-promises.md), so `impl Map[K: keys.StringKey, V: Coded] implements Coded` gives methods to a list of `Map.Entry`. For one value to have one meaning, no `Entry` may be `Coded`: then `List[T: Coded]` never stands for a list of entries, and code that has such a list is refused. The checker refuses an `impl` that would change this.

The law compares values in their order, and what `keepsJson` says of a `Map` includes that no key is there twice. A key that a text has twice is an error, as a field is, because to keep one of the two values would hide that the other is lost.

`StringKey` is an interface that only `string` implements, in a module that packages cannot use. Another way was `impl Map[string, V: Coded]`, with a type of the language in the place of a parameter. The parser and the search for methods would then have to know of parameters that are fixed.

## A record with a Map

The compiler writes functions for a field that is a `Map`, as it does for a `List`, because the values may be of types such as `u16`, which are not `Coded` by themselves.

Promises have the entries where code has the table, so a record with a `Map` is stored in another way than promises see it. What `ofJson` gives in promises can only be the declared type. So a promise that asks for an interface finds the methods of the declared type there, and a type in a file with code gets a declaration for promises, as one of `spec.sa` has. A type that contains itself and a `Map` is refused, because the prover does not find the proofs that the compiler writes for it.
