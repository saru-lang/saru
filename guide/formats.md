# Values in JSON and other formats

A type that says `implements json.Coded` has all that JSON needs. The compiler writes the functions from the declaration and proves that a value comes back as it was:

```python spec.sa
use std::encoding::json

type Server(host: string, port: int) implements json.Coded:
    invariant 0 < self.port < 65536

type Login = Open | Password(user: string, secretFile as "secret_file": string) implements json.Coded

type Config(servers: List[Server], login: Login, note: Option[string]) implements json.Coded

law configIsRead():
    text = "{\"servers\": [{\"host\": \"a\", \"port\": 80}], \"login\": {\"Password\": {\"user\": \"u\", \"secret_file\": \"k\"}}}"
    ensure json.decode[Config](text) == Ok(Config([Server("a", 80)], Password("u", "k"), None))

law configComesBack(config: Config):
    require config.isKeptInJson() and config.toJson().isValid(json.deepest)
    ensure json.decode[Config](json.encode(config)) == Ok(config)
```

```python config.sa
use std::encoding::json
use std::fs

proof configIsRead():
    pass

proof configComesBack(config: Config):
    json.isDecoded(config)

fn load(path: bytes) -> Result[Config, string]:
    text = try fs.read(path) else why: Err(why.text())
    return Ok(try json.decode[Config](text) else why: Err(why.text()))
```

- A field has the name in the text that `as` gives it, or else its own. So has a case.
- A case without fields is its name, as in `"login": "Open"`, and one with fields an object with that name for its only member.
- A field that is an `Option` may be missing or `null`. Every other field has to be there. What no field has the name of is passed over.
- A text that breaks an invariant is an error, and so is a number that is too large, or a field that is there twice. `why.text()` tells the place and the field: `at 40: servers[1].port is missing`.
- Fields can be `int`, `bool`, `f64`, `string`, `time.Time`, `time.Duration`, `uuid.Id`, `json.Value`, an `Option`, a `List` or a `Map[string, V]` of these, and types that implement the interface too, also as `type Page[T: json.Coded](items: List[T]) implements json.Coded`. JSON and XML have no bytes, so a field of `bytes` is refused there: `base64.encode(b, base64.Standard, true)` makes a string of them.
- `json.decode[List[Server]](text)` and `json.encode(servers)` work without a type for the whole.
- `json.encode(x)` requires `x.hasJson()`. That needs no proof where no field is a float, a `json.Value` or of a type with methods of its own. Otherwise ask with `if x.hasJson()`, because a NaN is not JSON.
- `json.parse(text)` gives a `json.Value` for a text whose form is not known: `Null`, `Bool`, `Number`, `String`, `Array` or `Object`. `v.member("name")` gives an `Option`.
- A type of the program that holds any JSON, such as the values of a query language, `implements json.Parsed`: it says what `null`, a number or an array without items is, and what one is with an item more. `json.parseAs[T](text)` then makes it straight from the text, in less time and memory than a `json.Value` that is turned into it, and promises `json.parsed[T](v)` for the `v` that `json.parse(text)` gives. `json.readAs[T](text, start)` reads one value of several and says where it ends.

`saru check` refuses a type with a field that the format cannot hold, and names it: an `Option` of an `Option`, a `u64`, a ghost field, an `impl` with `represents`. The type can then have methods of its own: all that the interface asks for, and a `proof` of its law.

## The other formats

| Write | For | Then use |
| --- | --- | --- |
| `implements xml.Coded` | an element for each field, and one named `item` for each element of a list | `xml.decode[T](text)`, `xml.encode(x, name)` |
| `implements sql.Coded` | a row, with a column for each field; `NULL` is `None` | `pool.records[T](command, most, args)`, and the same of a session |
| `implements sql.Cell` | a single place of a table, such as a choice without fields | as the type of a field |
| `implements cli.Coded` | the options of a command (`saru doc guide programs`) | `cli.parseAs(usual, args)`, `cli.help(program, usual, about)` |
| `implements cli.Word` | a single option, such as a choice without fields | as the type of a field |
| `implements format.Shown` | people, as in `Server(host: "a", port: 80)` | `format.show(x)` |

A type can implement several of them.

## A format of a package

An interface with `by` and a type asks the compiler for its functions. The methods of that type say how the format holds each kind of value, and the compiler calls them by these names. `saru doc std::cli` shows a small one, `OptionValue`:

| Kind of field | Writes | Reads |
| --- | --- | --- |
| `int`, `bool`, `f64`, `bytes`, `string` | `fromInt(n)`, `fromBool(b)`, `fromFloat(x)`, `fromBytes(s)`, `fromString(s)` | `toInt(self)`, … give an `Option` |
| `time.Time`, `time.Duration` | `fromTime(t)`, `fromDuration(d)` | `toTime(self)`, `toDuration(self)` |
| `List` | `fromList(items)` | `toList(self)` |
| `Map[string, V]` | `fromMembers(members)`, a list of a type with the fields `name: string` and `value` | `toMembers(self)` |
| `Option` that is an element of a list | `none()` | `isNone(self)`, which also makes a field `None` |
| record | `fromRecord(names, parts)`; a part is `None` for a field that is | `isRecord(self)`, `part(self, name)` |
| choice | `fromCase(name, fields)`, or `fromCase(name)` if cases cannot have fields | `caseName(self)`, `caseFields(self)` |

<!-- spec.sa
use std::encoding

pub type Value(text: bytes):
    fn fromInt(n: int) -> Value:
        return Value(n.decimal())

    fn toInt(self) -> Option[int]:
        n = int.parse(self.text, 10)
        return Some(n.value) if n is Ok else None

...
-->
```python spec.sa
pub interface Coded by Value:
    fn toYaml(self) -> Value
    fn fromYaml(value: Value) -> Result[Self, encoding.Mismatch]
    ghost fn isKeptInYaml(self) -> bool

    law yamlComesBack(self):
        require self.isKeptInYaml()
        ensure Self.fromYaml(self.toYaml()) == Ok(self)
```

- A kind without its methods is refused in the types that implement the interface. Only a `string` can do without: a format that has `fromBytes` and no `fromString` holds its bytes. `hasFloat(x)` and the like say for which values the format has something.
- `fromRecord` says by its first parameter whether the names of fields are a `List[string]` or a `List[bytes]`. The types of the parts may be others than that of the whole: a row of a table has cells, and they have no `fromRecord`.
- The interface asks for as much as the format can do: `format.Shown` only writes. The compiler knows a function by its types, so the names are free, and an `fn(self) -> bool` without `ghost` is whether the format has all that `self` holds.
- The proofs use what the methods promise: a `law … for Value.fromInt` that `toInt` gives the number back, and one `for Value.fromRecord` that `part` gives each part back. `encoding.join` and `encoding.find` keep the parts of a record and have this law. `toList`, `toMembers`, `part` and `caseFields` have an `ensure` that what they give is of a smaller `size` than `self`, so that types can contain themselves.
