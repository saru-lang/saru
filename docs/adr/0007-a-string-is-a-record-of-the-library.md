# A string is a record of the library

This replaces [0001](0001-text-is-bytes.md). A `string` is always valid UTF-8 and a `char` is one Unicode scalar value. The prover finds nothing about valid UTF-8 by itself, so a function that asked for `utf8.isValid(s)` made every caller prove it. A type carries the fact.

## Where the types come from

`std/builtin/string` declares both, as records with an invariant. The language gives them their names, which mean the same everywhere, and their literals. The other way was a kind of type beside `bytes` that the verifier knows to be valid. It would have had to assume the validity of each value, show it wherever one is made, and refuse each operation on a list that could break it, in `pkg/verify` and in every place of the frontend that takes a list. With a record all of this is there: an invariant is shown wherever a value is made and known wherever code has one, only the module of the type can change its fields, and a method is found by the name of the type. `pkg/kernel` and `pkg/verify` are unchanged.

`isText`, which the invariant speaks of, is `opaque`. Proofs outside of the module go by its laws, and the prover does not search in the definition of UTF-8.

As with every invariant, a `law` speaks of all values that can be written down, so one that needs a string to be valid says so in a `require`.

## Bytes from a string

Where `bytes` are wanted and a `string` stands, the checker puts the field with its bytes there. That is a conversion of one value at one place. `List[string]` is no `List[bytes]`, and a type parameter is one or the other, so a claim that was proved for the methods of one type is never used for the other. That confusion is what made `List[int]` and `bytes` two types in [0006](0006-types-of-the-language-are-coded-by-the-library.md).

## Which type a literal has

The place decides: a parameter, a field, a result, the type behind a name, or the value on the other side of an operator. A literal in brackets, as in `"abc"[i]`, is `bytes`, because a string has no positions. Where nothing says it, as in `x = "a"`, it is a `string`. A literal that is not valid UTF-8 needs a place that wants `bytes`.

Before this, `x = "a"` was `bytes`. In the library, 1,642 literals stand where no parameter, field or result says the type. Nearly all stand beside a value that does, and some 45 lines had to name the type. So the library compiles as it is, and its modules move to `string` one by one.

A literal is a constant of the program. It is shown to be valid once, however often it is used, and lending it copies nothing.

## What it costs

A `view string` is a view of a whole string, not of a part of one, because it shows a record. So what gives a part of a string gives a copy, where the same function on `bytes` can give a view.
