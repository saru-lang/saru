# The compiler writes the code between a type and a format

A type that says `implements json.Coded` gets its functions and proofs from the compiler, as [text of the language](../../pkg/frontend/derive.go) that goes the same way as text that somebody wrote. There are no types at run time, and no one writes a function for each field.

The checks and the kernel see this text and not where it came from. So a mistake of the part that writes it is a claim that fails, and nothing new has to be trusted.

The alternative was a library that goes through the fields of a value by itself, which needs a description of each type at run time or functions that run while the compiler does. The first cannot be proved for each type, and a wrong format would show only when the program runs. The second is a language of its own, and the types of its results would be known too late for a promise to speak of them.

What a format does with a number, a list or a record stays in its library, as the methods of the type after `by`. Their names are a convention and not an interface, because a format may lack some of them, and the types that need those are then refused with the name of the field.
