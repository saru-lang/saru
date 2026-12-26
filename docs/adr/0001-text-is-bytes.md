# Text has no type of its own

Replaced by [0007](0007-a-string-is-a-record-of-the-library.md).

Text is `bytes`, which is a list of bytes. There is no type `Text` whose values are always valid UTF-8.

What comes from outside of a program, such as a file, a header or a name in a directory, is bytes, and most of the library parses or writes such bytes. With a second type each of these places would convert, and each function on texts would be there twice, or take only one of the two. A promise would have to say which of them it means, although nearly all of them hold for any bytes.

What a type of its own would give can be had without it. A function that needs valid UTF-8 says so with `require utf8.valid(s)`, and the proof that it holds then costs nothing when the program runs. `f"..."` and `==` work on `bytes` as they are.

A type `Text` would be worth its price if programs often confused bytes with text, and a promise did not show it.
