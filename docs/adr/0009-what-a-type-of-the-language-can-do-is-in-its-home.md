# What a type of the language can do is in its home

`xs.sort()` needs no `use` line. A module of the library, the home of the type, has the function `sort`, and a function there that takes a list first is a method of `List`. Anything else the home has goes by the name of the type, such as the law `List.sortHas(xs, y)`. `std/builtin/` has a directory for each type, and [renamed.txt](../../std/renamed.txt) has every name of the old modules with its new form.

Both forms are calls of a function with one full name, which only the frontend knows. `pkg/kernel` and `pkg/verify` are unchanged. The other way was a block of methods in a declaration of `List`, as `string` has one. Its methods would have to share the bounds of `T`, and every law and helper would need a second place. As functions, each says what it asks: `sort[T: Ordered]` is there for a `T` with an order, and a list of anything else is refused with the name of what is missing.

## One name, one method

A claim about any `List[T]` is proved once. The checker then finds the methods in the code anew for each `T`, and what it finds there is not proved again. With `u8` for `T`, the list is `bytes`. If both had a `find`, the claim would be about one and the program would run the other. The same holds for a list of `Map.Entry`, which is a `Map` in promises.

So `bytes` can do all that a list can and more, and no name is a method of both. The checker refuses a library that has such a name, unless the bound of `T` keeps `u8` out, which is the rule of [0006](0006-types-of-the-language-are-coded-by-the-library.md). This is why the place of an element is `index` and that of a part is `find`, and why a range goes with `removeRange`, for `remove` is one of a `Map`.

Many methods made another gap wider. In promises, a type was taken for one that implements an interface if it had methods with the names. What the interface promises of them was then believed, and `1 == 2` was proved with `int`. A type now has to say that it implements the interface.

## Which method is meant

A value has the methods of its own type.

- A `string` has none of `bytes`, although it can stand where these are wanted. Otherwise `s.reverse()` would turn round the bytes of its characters. Its bytes are a step away, as in `s.bytes.sort()`, and the message says so.
- A literal is a `string` unless its place says otherwise, so `"a,b".split(",")` gives strings.
- A type that stands for a list has its own methods in code. To promises its value is the list, with the methods of one. Where the type has a method of that name which promises cannot use, the call is refused.
- What a method does to its value is in the first parameter of its `impl`: it reads it, changes it with `mut`, or takes it. One that changes a list gives the new list in promises, as `put` of a `Map` does.
- A method is only written on a value, and `List.sort(xs)` is refused, so that there is one way. A law speaks of several values alike, so it goes by the type.

## What it costs

A home is loaded if the program has one of its names behind a dot, and then only what is used is checked, because the library was proved as a whole. A home has types and constants as well, such as `bytes.Cut`. It can have parts. `mapParallel` is one of its own, because it brings the coroutines and the system with it. On an M-series Mac with a warm cache, `saru check` takes:

| Program | Before | Now |
| --- | --- | --- |
| Five lines without a method | 12 ms | 16 ms |
| A type of its own with a method `count` | 9 ms | 19 ms |
| One line that sorts a list | 152 ms | 20 ms |

Executables have the same size.

## The way there

`saru fmt` writes the old names anew from `renamed.txt`, for users as for the library, and the compiler tells the new form of a name whose module is gone. A module counts as gone when its directory is, so each type goes in by itself and everything is whole in between:

1. `xs.cut(n)` of the language becomes `xs.truncate(n)`, so that `cut` is free for texts.
2. `std::strings` goes to `bytes`. `string` gets the questions that it lacks, such as `contains`, in the same step, because the text of a program does not tell which of the two a value is.
3. `std::string` and most of `std::unicode` go to `string` and `char`. The tables of Unicode are loaded only for a program that asks for all letters. `std::unicode::utf8` is about bytes that may be no text, so it goes to `bytes`, as `b.charAt(i)`.
4. `std::strconv` goes to `int`, `f64` and `bool`, and `b.quote()` to `bytes`.
5. `std::map` and `std::set` go last. Their types have the methods already, and only ideas and laws get the name of the type.

6. `std::cmp` and `std::ops` go too, see [below](#what-makes-an-operator-work).

What stays a module is what only some programs name, such as the tables by the name of a script in `std::unicode`.

## What makes an operator work

`type Money(cents: int) implements Plus, Ordered` needs no `use` line, and neither do `min(a, b)` and `max(a, b)`. What gives a type of one's own an operator belongs to the language, as the operator does. All of it is in `std/builtin/operators`.

A program can have these names itself. What one means is settled for a module as a whole, by its declarations: if it declares a function, a type or an interface of that name, that is meant everywhere in it, and else that of the language. So it never depends on a type. An interface is known by its declaration and not by its name, and the full names of those of the language begin with a sign that no program can write. So a law that was proved with the `Ordered` of a program never counts where the language asks for its own, or the other way round. The cases of a type, as in `type Token = Plus | Minus`, are values and cannot stand where an interface does, so they take nothing away. Whoever declares `Ordered` and wants both writes `use std::builtin::operators` and `operators.Ordered`.

The methods are phrases, as `a.plus(b)` and `a.dividedBy(b)`, because `a.divide(b)` changes `a` in `std::math::big`, as `a.add(b)` does.

## What a call did outside

`effects`, the list of what a call did over the network and with files, is a word of promises, so what one can ask of it needs no `use` line either: `ensure effects.connects() == 1`. All of it is in `std/builtin/effects`, and nobody but the library adds to the list.

To proofs it is a `List[effects.Effect]`. A type of its own for the list would need laws that a list has already, such as that `a + b` is longer than `a`, and each proof of `std::net` and `std::os` rests on those. Its methods are found as those of `bytes`, which is a list too. No method of lists may have a name of theirs, so a name still means the same for each `T`.

The kinds of effects are common words, such as `Sent` and `Failed`, so they stand behind the same word, as `effects.Sent(line, data)`. The name behind the dot decides which of the two is meant: what takes such a list first is a method of the value, and all else belongs to the module. A parameter with the name `effects` hides the module, so a function that takes such a list calls it `did`. A `use` line cannot give a module this name.

## Names that programs show

- `s.startsWith("a")` and `endsWith`, as in Python, Rust and JavaScript, though the name of a `bool` begins with `is`, `has`, `can` or `are` otherwise. Everybody looks for these two.
- `xs.index(x)` finds an element, and `b.find("ab")` a part. `bytes` have both, and one word for two questions would be a name with two methods.
- `"É".toLower()` gives `"é"`, as people expect. `toLowerAscii`, `toUpperAscii` and `isSameIgnoringAsciiCase` leave every other letter as it is. Protocols and formats need those: to them, a name of a header or a host that differs in another letter is another name, and `"K"` as the sign for kelvin must not pass for a `k`. `string` and `bytes` have the three under one name, and `bytes` have only these. So whoever changes a parameter from `bytes` to `string` does not change what a check means.
- In code, a method that changes a value gives it back if nobody owns it yet, so `people.filter(f).sortBy(g).map(h)` can be written as promises have it. On a variable it stands alone, because it would change what somebody owns. The frontend writes such a chain as the statements that it stands for: the value gets a name, the method changes it, and the next one is called on the name. So the verifier sees nothing that a program could not write.
- `Written`, which a type implements to stand in `f"{x}"`, is with `Plus` and `Ordered`. The text is syntax of the language, so what a type needs for it is as well.
