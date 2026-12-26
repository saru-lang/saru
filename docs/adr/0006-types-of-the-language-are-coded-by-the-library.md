# Types of the language are Coded by the library, but for lists of whole numbers

`json.decode[List[Server]](text)` needs a `List` that implements `json.Coded`. The module of the interface says so, as `impl List[T: Coded] implements Coded:`, and gives the methods and the proof as for any type. The frontend finds these methods by the type at hand. No part of JSON is in the compiler, and nothing is proved anew for each list. Only the standard library can write such an `impl`, so no two packages can give a type different methods.

Promises know `List[int]` and `Bytes` as one type, because [text is bytes](0001-text-is-bytes.md). A generic claim is proved once for every `T`. If a `List[T]` had methods for a `T` that can be a whole number, that claim would hold for a list and be used for a text, and something false would be proved. So code is refused a list of whole numbers there, and generic code a list of a bare type parameter. As a field such a list works, because the compiler writes the methods of a record from the declaration, which tells the two apart.

A `map.Map` is left out. The law of `Coded` compares values as they are stored, and two maps with the same entries can be stored in different ways, so it does not hold for them.
