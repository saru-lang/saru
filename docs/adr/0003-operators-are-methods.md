# Operators are methods, and mean the same in proofs

An operator between values of declared types is a call of a method, which the frontend puts in its place. The prover, the interpreter and the code generator know only the operators of numbers and lists, so nothing new has to be trusted there.

The method belongs to an interface, so that a reader sees in the declaration of a type which operators it has. The interfaces of `std::ops` leave the type on the right and the result open and state no laws. A time plus a length of time is no `Self`, adding floats has no order that does not matter, and an amount of money needs a `require`, so any law would shut out types that people add every day. Proofs lose nothing by it, because they know what the method of a type at hand gives. Generic code does need laws, and states those that it needs in an interface of its own.

A type can stand for a number in promises, where `+` then is that of numbers. Code runs the method instead. So the frontend adds to each such method the claim that it gives what the operator means in promises, or a promise and the code that keeps it could speak of two different things.

`<` comes from `cmp.Ordered` and not from an interface beside it, because `a <= b` is `not b < a` only for an order in which no two values share a place.
