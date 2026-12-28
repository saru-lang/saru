# Grammar

This is the form of a file. What a form means, and where a check refuses it although it has the right form, is in the other pages.

In the rules, `"x"` is a word or a sign as it is written, `[ ]` may be left out, `{ }` stands any number of times, and `|` separates choices. `LIST(x)` is `x { "," x } [ "," ]`, or nothing.

## Words and lines

```
NAME    = ( letter | "_" ) { letter | digit | "_" }
NUMBER  = digits | "0x" hex digits | "0o" octal digits | "0b" binary digits, with "_" between digits
FLOAT   = digits "." digits [ "e" [ "+" | "-" ] digits ] | digits "e" [ "+" | "-" ] digits
TEXT    = '"' characters '"'
FORMAT  = 'f"' characters and { expr } '"', where {{ is one {
CHAR    = "'" one character "'"
COMMENT = "#" up to the end of the line
```

The names of types and constructors begin with a capital letter, and all others do not. These words are never names:

```
code:     fn type interface implements use pub const impl
          if elif else match case for in while break continue return pass
          mut move view and or not is try spawn true false self Self
          len int bool f64 u8 u16 u32 u64 List bytes string char range
proofs:   law proof lemma ghost opaque represents
          require ensure invariant decreases assert implies all any old
neither:  i8 i16 i32 f32 float Bytes
```

The first four behind `neither` are for types that a later version has, and the other two are refused because `f64` and `bytes` are meant.

These have a meaning in one place and are names everywhere else: `as`, `by`, `from`, `with`, `extern` and `slow`, `result` in an `ensure`, and `sum`, `size`, `set`, `hash` and `embed` ahead of a bracket.

A line ends a declaration, a member or a statement. It goes on within brackets, and where the next line stands further to the right and cannot begin anything of its own, as one that begins with an operator. A `BLOCK(x)` is a colon and then lines of `x`, each indented by four spaces more than the line with the colon. Tabs indent nothing.

## Declarations

```
file       = { [ "pub" ] declaration }

declaration = "use" NAME { "::" NAME } [ "as" NAME ]
            | "const" NAME [ ":" type ] "=" expr
            | "type" NAME [ generics ] ( fields | "=" cases | "=" type ) [ implements ] [ BLOCK(member) ]
            | "interface" NAME [ generics ] [ "by" path ] BLOCK(asked)
            | "law" NAME [ generics ] params [ "for" path ] BLOCK(claim)
            | function
            | "impl" NAME [ generics ] [ "=" cases ] BLOCK(member)

function   = ( [ "opaque" ] "fn" | "impl" | "proof" | "lemma" ) NAME [ generics ] params [ "->" answer ] [ BLOCK(claim | statement) ]
answer     = ( [ NAME ":" ] gives | "(" [ NAME ":" ] gives { "," [ NAME ":" ] gives } ")" ) [ "from" NAME { "," NAME } ]

generics   = "[" LIST( NAME [ ":" path { "+" path } ] ) "]"
params     = "(" LIST( [ "mut" | "move" | "ghost" ] ( "self" | NAME ":" type [ "=" expr ] ) ) ")"
fields     = "(" LIST( [ "ghost" ] NAME [ "as" TEXT ] ":" type ) ")"
cases      = NAME [ "as" TEXT ] [ fields ] { "|" NAME [ "as" TEXT ] [ fields ] }
implements = "implements" path { "," path }

member     = [ "pub" ] function
           | [ "pub" ] [ "ghost" ] NAME ":" type
           | "represents" expr
           | "invariant" expr
asked      = [ "ghost" ] "fn" NAME params [ "->" answer ] [ BLOCK(claim) ]
           | "law" NAME params BLOCK(claim)

claim      = "require" expr | "ensure" expr | "decreases" expr { "," expr } | NAME [ ":" type ] "=" expr
path       = NAME [ "." NAME ]
type       = "int" | "u8" | "u16" | "u32" | "u64" | "bool" | "f64" | "bytes" | "string" | "char" | "List" "[" type "]"
           | "view" type | "Self" | path [ "[" LIST( type ) "]" ] | "fn" "(" LIST( [ "move" ] type ) ")" "->" gives
gives      = type | "(" gives { "," gives } ")"
```

`Map`, `Set`, `Option`, `Result`, `Void`, `Shared`, `Atomic` and `Channel` are types too, and no other name can be one of these. `Sender`, `Receiver` and `Coroutine` mean those of the language unless a module declares its own.

Behind an arrow, the types that `Option` and `Result` have in brackets are `gives` too.

An `impl` is that of a function if a bracket `(` follows its name and generics, and that of a type otherwise. Only an `impl` and a function that an interface asks for or already promises may end without a block. `spec.sa` has no `impl`, `proof` or `lemma`, and no `move`, `view`, `from` or size of a number. The standard library also has functions that the system does and proofs of what is taken for granted, which begin with `extern`, and an `impl` of `int`, `List[T: NAME]` and the like, or of a type of another module, which gives them what an interface asks for.

## Statements

```
statement  = [ "mut" ] NAME [ ":" type ] "=" expr
           | place ( "=" | "+=" | "-=" | "*=" | "//=" | "%=" ) expr
           | [ "mut" ] NAME "," [ "mut" ] NAME { "," [ "mut" ] NAME } "=" expr
           | "if" expr BLOCK(statement) { "elif" expr BLOCK(statement) } [ "else" BLOCK(statement) ]
           | "match" [ "move" ] expr BLOCK(case)
           | "while" expr BLOCK(loop)
           | "for" NAME [ "," NAME [ "," NAME ] ] "in" ( [ "move" ] expr | "range" "(" expr [ "," expr ] ")" ) BLOCK(loop)
           | "return" [ expr ] | "break" | "continue" | "pass"
           | "assert" expr [ BLOCK(statement) ]
           | "proof" BLOCK(statement)
           | expr
loop       = "invariant" expr | "decreases" expr { "," expr } | statement
case       = "case" pattern [ "if" expr ] ( BLOCK(statement) | ":" statement )
pattern    = shape { "|" shape }
shape      = NAME | "_" | path [ "(" LIST( pattern ) ")" ] | "(" pattern { "," pattern } ")" | [ "-" ] NUMBER | TEXT | CHAR | "true" | "false"
place      = expr that ends in a name, a field or an index
```

Three names behind `for` are the place, the key and the value of a `Map`. Behind `=` and `return` a `match` may stand in the place of `expr`, where each case has one `expr` that it gives. Behind `=`, a case may have `"return" [ expr ]` instead.

## Expressions

From what binds least to what binds most:

| Form | |
| --- | --- |
| `a if c else b` | reads from the right; an `implies` in `c` needs brackets, as it does behind `in` and `if` within `all` and the like |
| `p implies q` | reads from the right |
| `p or q` | |
| `p and q` | |
| `not p` | |
| `== != < <= > >=`, `x in xs`, `x not in xs`, `x is Case`, `x is not Case` | the first six may be chained: `0 <= i < n` |
| `a \| b` | |
| `a ^ b` | |
| `a & b` | |
| `a << b`, `a >> b` | |
| `a + b`, `a - b` | |
| `a * b`, `a // b`, `a / b`, `a % b` | |
| `-a`, `mut a`, `try a`, `spawn f(x)` | |
| `a.name`, `a.name(x)`, `a.with(name = x)`, `a[i]`, `a[i:j]`, `f(x)`, `a[i](x)`, `f(x)(y)` | |

```
primary    = NUMBER | FLOAT | TEXT | FORMAT | CHAR | "true" | "false" | "(" expr { "," expr } ")"
           | path [ types ] [ arguments ]
           | "[" LIST( expr ) "]" | "[" expr each "]"
           | "{" expr ":" expr { "," expr ":" expr } [ "," ] "}" | "{" expr { "," expr } [ "," ] "}"
           | ( "all" | "any" | "sum" ) "(" expr each ")"
           | "len" "(" expr ")" | "old" "(" NAME ")" | "f64" [ "." NAME ] "(" LIST( expr ) ")"
           | "fn" "(" LIST( NAME ) ")" "=" expr
each       = "for" NAME "in" ( [ "move" ] expr | "range" "(" expr [ "," expr ] ")" | "int" ) [ "if" expr ]
types      = "[" LIST( type ) "]"
arguments  = "(" LIST( [ NAME "=" ] expr ) ")"
try        = "try" expr [ "else" [ NAME ":" ] expr ]
```

Braces with a colon are a `Map`, and those without one a `Set`. `all(p(n) for n in int)` speaks of every whole number, so only promises and proofs can say it.
