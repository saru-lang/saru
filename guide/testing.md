# Tests

`saru check` proves that the code does what `spec.sa` says. It cannot tell whether `spec.sa` says what somebody wants, and it does not look at the program as a whole. A test does that: it starts the program and looks from outside, as a person or another program does.

**When a test fails, the spec lacks something or says it wrongly.** So repair that first: change `spec.sa` until `check` refuses the code, and then the code until it is proved. If the mistake is in `main`, which promises nothing, move that part into a function with a promise. `spec.sa` belongs to the person who asked, so show them what changes.

Write a test for

- each thing that somebody does with the program,
- how it refuses what it cannot do,
- what somebody outside does otherwise than expected, such as a server that breaks off or sends nonsense.

Write none for each rule of the spec. A rule is a promise, and holds for every input. A test that starts no program is refused.

## Starting a program

The files in `tests/` belong together. `build` leaves them out, and `check` names only the mistakes that keep them from being read, such as a wrong type, and proves nothing of them. A `fn` there without parameters and without a result is a test if no other `fn` calls it, and every other is a helper, which some test has to use.

<!-- main.sa
use std::os

fn main(args: List[bytes]) -> int:
    mut total = 0
    for arg in args:
        price = int.parse(arg)
        if price is Err or not 0 <= price.value <= 1000 or total > 1_000_000:
            _ = os.stderr().write(f"{arg} is no price\n")
            return 2
        total += price.value
    return 0 if os.stdout().write(f"{total}\n") is Ok else 1
-->
```python tests/total.sa
use std::test

fn pricesAreAdded():
    done = test.run(["3", "5"])
    test.equal(done, test.Ended("8\n", "", 0))

fn whatIsNoPriceIsNamed():
    for wrong in ["", "x", "-1"]:
        done = test.run([wrong.clone()])
        test.equal(done.errors, f"{wrong} is no price\n", of = f"the price {wrong}")
        test.equal(done.status, 2)
```

- `test.run(args)` runs the program of the package to its end. `input`, `environment` such as `["LANG=C"]`, and `limit` can be named. A program that goes on after the `limit` of 10 seconds is ended, and the test has failed.
- `test.equal(got, wanted)` notes a difference with its line, and the test goes on. `of` tells several cases apart.
- `test.check(holds, why)` ends the test if that does not hold, and what it looks at is known behind it. Tests are proved like all code, so after `test.check(len(lines) == 3)` the line `lines[2]` is there.
- Each test has a directory of its own, which is empty at first and in which its programs start. `fs.write("prices.csv", "3\n")` ahead of `run` gives them a file, and `embed("prices.csv")` is a file in `tests/`.
- A test uses `std::` alone, and no module of the package.

## A server

`test.serve` starts a program that goes on, and gives it back when it accepts a connection. The program is told where to listen: `test.address` stands for a free address of this computer such as `127.0.0.1:20480`, and `test.port` for its port, also within an argument or a variable, as in `f"--port={test.port}"`.

<!-- main.sa
use std::errors
use std::net
use std::net::http

type Hello(greeting: string) implements http.Handler:
    fn isRight(self, request: http.Request, response: http.Response) -> bool:
        return response.status == 200

    fn serve(self, request: http.Request, client: net.Address) -> http.Response:
        return http.Response(200, http.Plain, [], f"{self.greeting}")

fn main(args: List[bytes]) -> Result[Void, errors.Problem]:
    return http.serveAt(args[0] if len(args) > 0 else "", Hello("hello"))
-->
```python tests/hello.sa
use std::net::http
use std::test

fn everybodyIsGreeted():
    mut server = test.serve([test.address])
    answer = http.get(f"http://{server.address}/")
    test.check(answer is Ok)
    test.equal(answer.value.body, "hello")
    ended = server.stop()
    test.equal(ended.errors, "")
```

- What talks to the server is the library: `std::net::http`, `std::net::http::websocket`, `std::net`.
- The first connection says nothing, because it only shows that the server is there.
- `server.stop()` asks the program to end, as `kill` does, and gives what it wrote. Without it, the program ends with the test, whether that fails or not.

## What the program needs from outside

Nothing in the code is replaced for a test. The program is given the address of a real database, or that of a server that the test runs itself with `std::net` and `spawn`. If the real thing is not there, the test is skipped and says what it lacks:

<!-- main.sa
use std::os

fn main(args: List[bytes]) -> int:
    return 0 if os.stdout().write(f"{len(args)}\n") is Ok else 1
-->
```python tests/count.sa
use std::os
use std::test

fn rowsAreCounted():
    database = os.environmentVariable("DATABASE")
    if database is None:
        test.skip("the address of a database in DATABASE")
    test.equal(test.run([database.value.clone()]).output, "1\n")
```

To compare with another program, find it with `process.find("jq")` of `std::os::process` and run it. Give it a limit, and let `test.check` fail if it has no answer: two programs that both ran out of time agree on nothing.

## A library

The tests of a library start what is in its `examples/`, which shows its users how to use it: `test.run(["3"], program = "examples/query")`. The path is written out or a `const`, because `saru test` builds the programs first. What makes no good example needs no test, since the spec says it.

## Running them

`saru test DIR` proves the program and the tests, runs them, several at a time, and ends with 1 if one fails or is not proved:

```sh
$ saru test DIR
passed   whatIsNoPriceIsNamed  0.02 s
failed   pricesAreAdded  0.01 s
  tests/total.sa:5: wanted "8\n", and came "7\n"
1 passed, 1 failed, 0 skipped
```

- `--only pricesAreAdded` runs one test and builds only what that starts. `--json` gives the whole texts, of which a line shows what is around the first difference.
- `--program FILE` starts that file and builds no program, to try what people download. It is taken as it is, so the package is not proved again and nothing looks at its memory.
- `--strict` fails for a test that is skipped too. Use it in CI, where all that the tests need is there.
- The programs are built as with `--check-memory`: freed memory is overwritten, so that a use of it shows, and a program that leaves memory at its end fails the test.
- What has not changed since the last time is not built again, so only the tests take time.
- A test ends after a minute and has failed then. Split one that takes longer.
