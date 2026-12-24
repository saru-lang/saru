# Examples

Run one with `saru run`, as in `bin/saru run examples/basics sort 3 1 2`.

| Example | What is proved |
| --- | --- |
| [basics](basics) | Largest element, counting, and an in-place sort |
| [search](search) | Binary search |
| [ledger](ledger) | Accounts and transfers read from text; transfers keep the total and never overdraw |
| [json](json) | A JSON reader and compact writer |
| [words](words) | Word counts on the hash table |
| [rooms](rooms) | Room bookings read from text; accepted bookings never overlap |
| [rle](rle) | Run-length coding; decoding an encoding gives back the input |
| [shop](shop) | Customers, stock, orders and refunds; nobody goes into debt, nothing is oversold, and the till always agrees with the open orders. `online` serves the same shop over HTTP, and its state after a restart is that of the requests in its log |
| [tasks](tasks) | A to-do list in a file, as a command-line program; writing it never loses a task that it had, and a file that cannot be read stays as it is |
| [matrix](matrix) | Multiplying matrices of floats, on one processor and on all of them; both give the same bits as the promise |
| [fetch](fetch) | A command that prints what an address of the web gives, over HTTP or HTTPS; it shows a reply only when it is whole |
| [compiler](compiler) | Compiling arithmetic for a stack machine keeps its value |

`fetch` is a command that uses the network:

```sh
bin/saru run examples/fetch fetch https://api.github.com/zen
```

`shop` is also a service, which runs until it is stopped:

```sh
bin/saru run examples/shop online 8080 shop.log
```
