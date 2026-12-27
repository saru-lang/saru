# Values of a type in JSON and other formats

A type that says `implements json.Coded` has all that JSON needs. The compiler writes the functions from the declaration and proves that a value comes back as it was, so nobody writes a function for each field:

```python
use std::encoding::json

type Server(host: string, port: int) implements json.Coded:
    invariant 0 < self.port < 65536

type Login = Open | Password(user: string, secretFile as "secret_file": string) implements json.Coded

type Config(servers: List[Server], login: Login, note: Option[string]) implements json.Coded

fn reread(text: bytes) -> Result[string, json.Problem]:
    c = try json.decode[Config](text)
    return Ok(json.encode(c))
```

This text is a `Config`:

```json
{"servers": [{"host": "a", "port": 80}], "login": {"Password": {"user": "u", "secret_file": "k"}}}
```

- A field has the name in the text that `as` gives it, or else its own. So has a case.
- A case without fields is its name, as in `"login": "Open"`, and one with fields an object with that name for its only member.
- A field that is an `Option` may be missing or `null`, and is `None` then. Every other field has to be there. What no field has the name of is passed over.
- A text that breaks an invariant is an error, and so is a number that is too large for a stored type such as `u16`, or a field that is there twice. `why.text()` of the `json.Problem` tells the place and the field: `at 40: servers[1].port is missing`.
- What `encode` gives is a `string`, so it is valid UTF-8. Text that is not is an error when it is read.
- Text is a field of the type `string`. JSON and XML have no bytes, so a field of `bytes` is refused there. What is no text goes in a `string` with what `base64.encode(b, base64.Standard, true)` gives. A database has a kind for bytes, and `sql`, `cli` and `format` take them.
- A field that is a `Map[string, V]` is an object with a member for each entry, in the order of the `Map`. A key that the text has twice is an error, as a field is. Other keys than a `string` are refused, and so is a type that contains itself and a `Map`.
- A type of a field implements the same interface, and a type parameter has it for its bound: `type Page[T: json.Coded](items: List[T]) implements json.Coded`. A field of the type `json.Value` holds any JSON.
- A program that does not know the form of a JSON text takes it apart itself: `v = try json.parse(s)` gives a `json.Value`, which is `Null`, `Bool`, `Number`, `String`, `Array` or `Object`. `v.member("name")` gives an `Option`, and `v.text()` writes it. That requires `v.hasValidNumbers()`, because a `Number` can hold any digits. It is known for what `parse` and `Value.fromInt` give, and code can ask for the rest.
- A `time.Time` is a text of RFC 3339, `"2026-12-23T19:04:05Z"`, and a `time.Duration` one such as `"1m30s"`. In a database the first is a time of its own kind, and the second a whole number of nanoseconds.
- A `uuid.Id` is its text in JSON and in a place of a database, from which it can also be read as 16 bytes.
- Private fields are written and read as well, because it is the module of the type that says `implements`.
- `json.encode(x)` requires `x.hasJson()`. That needs no proof where no field is a float, a `json.Value` or of a type with methods of its own. Otherwise ask with `if x.hasJson()`, because a NaN is not JSON.

## Values that are no record

`json.decode[List[Server]](text)` and `json.encode(servers)` work without a type for the whole, and so do `int`, `bool`, `f64`, `string`, `time.Time`, `time.Duration`, an `Option`, which is `null` if it is `None`, a `Map[string, V]`, and lists of all these. They also stand for a type parameter, as in `Page[int]`.

- `u8`, `u16` and `u32`, a `Map` of them, and a `List` of the last two have to be fields, as in `type Ports(all: List[u16]) implements json.Coded`.
- `xml.decode[List[Server]](text)` works for the same types but `Option` and `Map`: an element that is missing cannot be the whole, and the name of an element is not any text. `format.show(x)` takes them all, and `bytes`.
- `sql` and `cli` hold types that a program declares, because a column and an option need the name of a field.

## What no format can hold

`saru check` refuses a type with a field that the format cannot hold, and names the field. An `Option` of an `Option`, a `u64`, a ghost field, an invariant that uses `self` other than for its fields, an `impl` with `represents`, and a type that contains itself by way of a type parameter, as `Page[Node]` in `Node`, are such cases for all formats. The type can then have methods of its own: all that the interface asks for, and a `proof` of its law.

## What is proved

The law `jsonComesBack` of the interface says that `T.fromJson(x.toJson()) == Ok(x)` for every `x` with `x.isKeptInJson()`, which every value has whose numbers fit in 64 bits and whose floats JSON can write. A program that promises this of a text uses `json.isDecoded`:

```python
law keeps(c: Config):
    require c.isKeptInJson() and c.toJson().isValid(json.deepest)
    ensure json.decode[Config](json.encode(c)) == Ok(c)

proof keeps(c: Config):
    json.isDecoded(c)
```

`isValid` limits how deep a value may nest, because `parse` refuses what is deeper.

## The other formats

| Write | For | Then use |
| --- | --- | --- |
| `implements xml.Coded` | an element for each field, and one named `item` for each element of a list; an attribute is read like an element | `xml.decode[T](text)`, `xml.encode(x, name)` |
| `implements sql.Coded` | a row, with a column for each field; `NULL` is `None` | `pool.records[T](command, most, args)`, and the same of a session, `sql.decodeRow[T](names, cells)` |
| `implements sql.Cell` | a single place of a table, such as a choice without fields | as the type of a field |
| `implements cli.Coded` | [the options of a command](programs.md#options), where a `bool` is a switch | `cli.parseAs(usual, args)`, `cli.help(program, usual, about)` |
| `implements cli.Word` | a single option, such as a choice without fields | as the type of a field |
| `implements format.Shown` | people, as in `Server(host: "a", port: 80)` | `format.show(x)` |

A type can implement several of them.

## A format of a package

An interface with `by` and a type asks the compiler for its functions. The methods of that type say how the format holds each kind of value, and the compiler calls them by these names:

| Kind of field | Writes | Reads |
| --- | --- | --- |
| `int`, `bool`, `f64`, `bytes`, `string` | `fromInt(n)`, `fromBool(b)`, `fromFloat(x)`, `fromBytes(s)`, `fromString(s)` | `toInt(self)`, … give an `Option` |
| `time.Time` | `fromTime(t)` | `toTime(self)` |
| `time.Duration` | `fromDuration(d)` | `toDuration(self)` |
| `List` | `fromList(items)` | `toList(self)` |
| `Map[string, V]` | `fromMembers(members)`, a list of a type with the fields `name: string` and `value` | `toMembers(self)` |
| `Option` that is an element of a list | `none()` | `isNone(self)`, which also makes a field `None` |
| record | `fromRecord(names, parts)`; a part is `None` for a field that is | `isRecord(self)`, `part(self, name)` |
| choice | `fromCase(name, fields)`, or `fromCase(name)` if cases cannot have fields | `caseName(self)`, `caseFields(self)` |

```python
pub interface Coded by Value:
    fn toYaml(self) -> Value
    fn fromYaml(v: Value) -> Result[Self, encoding.Mismatch]
    ghost fn isKeptInYaml(self) -> bool

    law yamlComesBack(self):
        require self.isKeptInYaml()
        ensure Self.fromYaml(self.toYaml()) == Ok(self)
```

- A kind without its methods is refused in the types that implement the interface. Only a `string` can do without: a format that has `fromBytes` and no `fromString` holds its bytes.
- `fromRecord` says by its first parameter whether the names of fields are a `List[string]` or a `List[bytes]`.
- The interface asks for as much as the format can do. `format.Shown` only writes. The compiler knows a function by its types, so the names are free, and an `fn(self) -> bool` without `ghost` is whether the format has all that `self` holds.
- `hasFloat(x)` and the like say for which values the format has something. Without them it is all.
- The types of the parts may be others than that of the whole. A row of a table has cells, and they have no `fromRecord`, so a record within a record is refused there.
- The proofs use what the methods promise. A `law … for Value.fromInt` that `toInt` gives the number back, and one `for Value.fromRecord` that `part` gives each part back, are what they need. `encoding.join` and `encoding.find` keep the parts of a record as `encoding.Part[string, Value]`, or with `bytes` for the names, and have this law. `toList`, `toMembers`, `part` and `caseFields` have an `ensure` that what they give is of a smaller `size` than `self`, so that types can contain themselves.
