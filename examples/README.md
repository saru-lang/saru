# Examples

Each example uses the standard library wherever it can, and writes itself only what is its own. Its first comment says what it shows and how to run it. The commands behind `$` run as they stand, in a clone of this repository, and print what is written below them.

Read them in this order.

## First steps

| Example | What it shows |
| --- | --- |
| [words](words) | A command that reads a file and counts its words in a `Map`; every count is right |
| [json](json) | A command that reads JSON and writes it for people |
| [poll](poll) | A small JSON API: a poll in which one coroutine has the votes, and a vote changes no other count |
| [basics](basics) | Largest element, counting, and a sort, each with a loop and what it takes to prove it |

## Programs

| Example | What it shows |
| --- | --- |
| [tasks](tasks) | A to-do list in a file; no command loses a task, and the file is read again as it was written |
| [fetch](fetch) | A command that prints what an address of the web gives. It is a `main` alone, without promises of its own |
| [servers](servers) | Settings read from JSON and written as JSON, as XML or for people, by the declarations of their types alone |
| [keys](keys) | Looking for weak keys with several workers and two channels; no key is called weak without a factor that shows it |
| [notes](notes) | A web application: routes, pages, a form, files within the program, a JSON interface and a WebSocket. A new note is found by its number, and no other one changes |
| [shop](shop) | Customers, stock, orders and refunds; nobody goes into debt, nothing is oversold, and the till always agrees with the open orders. It is served over HTTP, and its state after a restart is that of the requests in its log |
| [triangle](triangle) | A window on macOS with a triangle that the graphics processor turns. No promise tells what a picture shows |
| [birthday](birthday) | Snow, a tree and a cake for Christmas and a birthday, with music that the program composes; on macOS |

## Proofs

| Example | What is proved |
| --- | --- |
| [search](search) | Binary search finds what is there |
| [rle](rle) | Run-length coding: decoding gives back what was encoded |
| [rooms](rooms) | Room bookings read from text: accepted bookings never overlap |
| [compiler](compiler) | Compiling arithmetic for a stack machine keeps its value |
| [log](log) | A record that a log has accepted is there after a loss of power, whenever that comes |

The programs that are compared with those of other languages stand in [bench/programs](../bench/programs).
