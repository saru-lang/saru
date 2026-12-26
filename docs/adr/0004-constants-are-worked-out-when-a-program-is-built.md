# Constants are worked out when a program is built

A constant that is no plain number or text is a function without parameters to the prover, and a view of bytes in the program to code. The claims about its value, such as that each number of a table fits in 32 bits, are proved once and where it is declared. A proof that uses a constant unfolds it only when it needs the value, so a long table costs those nothing that do not look into it.

The interpreter works out the value, as it does for the counterexamples of a failed proof, and the code generator lays it out. Making the value when it is first read would take a lock or an order in which modules start, and would hold memory that nobody frees. A constant that has to be computed for longer than a few million steps is refused, because every build would wait for it.

Whether a value can lie in the program follows from its type. What counts its owners, is closed at the end, changes later or points into other memory cannot, since nobody owns a constant.

The value of a parameter that a call leaves out is such a constant too, and stands in the promise, where callers look for what they have to give. The frontend puts it in the call. For a method of an interface the interface alone says it: a caller that holds only the interface does not know the type behind it, and the same call would otherwise mean two things.
