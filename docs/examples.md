# Examples

`tasks`, `servers`, `fetch`, `notes`, `shop`, `triangle` and `birthday` are programs, which `bin/saru run examples/tasks add buy milk` runs. Of the others, `saru run` takes a function, as in `bin/saru run examples/basics sort 3 1 2`.

| Example | What is proved |
| --- | --- |
| [basics](../examples/basics) | Largest element, counting, and an in-place sort |
| [search](../examples/search) | Binary search |
| [ledger](../examples/ledger) | Accounts and transfers read from text; transfers keep the total and never overdraw |
| [json](../examples/json) | A JSON reader and compact writer |
| [words](../examples/words) | Word counts on the hash table |
| [rooms](../examples/rooms) | Room bookings read from text; accepted bookings never overlap |
| [rle](../examples/rle) | Run-length coding; decoding an encoding gives back the input |
| [shop](../examples/shop) | Customers, stock, orders and refunds; nobody goes into debt, nothing is oversold, and the till always agrees with the open orders. It is served over HTTP, and its state after a restart is that of the requests in its log |
| [log](../examples/log) | A log in a file; a record that was accepted is there after a loss of power, whenever that comes |
| [tasks](../examples/tasks) | A to-do list in a file, as a command-line program; what it writes has every task that it read |
| [servers](../examples/servers) | Settings read from JSON and written as JSON, as XML or for people, with options, by the declarations of their types alone; none is lost on the way through JSON |
| [matrix](../examples/matrix) | Multiplying matrices of floats, on one processor and on all of them; both give the same bits as the promise |
| [keys](../examples/keys) | Looking for weak keys with a pool of workers and two channels; no key is called weak without a factor that shows it |
| [poll](../examples/poll) | A poll on the web, where every connection is a coroutine and one coroutine owns the votes; every answer is a count or "not found", and `POST /close` ends the program with the result. That no vote is lost is tested, not proved |
| [notes](../examples/notes) | A board of notes on the web: routes, pages, a form, files within the program, a JSON interface and a WebSocket that tells of new notes, with a log around all of it. A new note is found by its number, and no other one changes |
| [fetch](../examples/fetch) | A command that prints what an address of the web gives, over HTTP or HTTPS. It is a `main` alone, without promises of its own |
| [triangle](../examples/triangle) | A window on macOS with a triangle that the graphics processor turns. No promise tells what a picture shows |
| [birthday](../examples/birthday) | Snow, a tree and a cake for Christmas and a birthday, with music that the program composes; on macOS. Beside bounds and overflow nothing is promised |
| [compiler](../examples/compiler) | Compiling arithmetic for a stack machine keeps its value |

`fetch` is a command that uses the network:

```sh
bin/saru run examples/fetch https://example.com
```

`triangle` opens a window. The left and right keys change its speed, the space bar stops it, and Escape ends the program:

```sh
bin/saru run examples/triangle
```

`birthday` opens a window as well. A click sets off fireworks, the space bar blows the candles out, M holds the music, and Escape ends the program:

```sh
bin/saru run examples/birthday
```

`poll` serves until somebody closes it:

```sh
bin/saru run examples/poll poll 8080
curl -X POST localhost:8080/tea
curl -X POST localhost:8080/close
```

`shop` runs until it is stopped, and goes on with the same log when it starts again:

```sh
bin/saru run examples/shop 8080 shop.log
```
