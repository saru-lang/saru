# The web site

It shows the language and its library to people who review their design and do not write Saru. [Astro](https://astro.build) with [Starlight](https://starlight.astro.build) builds it into files, and nothing runs on a server.

```sh
npm ci && npm run dev
```

This needs Go too, because the pages of the library and the table of names are made from `std/*/spec.sa` by [cmd/stddocs](../cmd/stddocs). Names are read with the parser of the compiler, so a module that is new or renamed needs no change here.

| Where | What |
| --- | --- |
| `programs/` | The programs of the tour, and beside each what `saru` says of it |
| `src/pages/` | The pages |
| `src/features/names/acts.json` | Which words of the table of names stand for one act. This is the only thing about names that is written by hand |
| `grammars/` | The colors of Saru, from [vscode-saru](https://github.com/saru-lang/vscode-saru) and ahead of it |

## A page of the tour

A page shows only what was run. `go test ./site/programs` builds and runs each program and compares its output, or the messages that refuse it, with `output.txt` and `check.txt` beside it. When a message has changed and the page is still true with the new one, `go test ./site/programs -update` writes it down.

The programs in other languages are in `_others`, which Go passes over. Nothing runs them, so run each after a change.

## Before a pull request

```sh
npm run check && npm test && npm run build && npm run links
```

## Where it runs

Cloudflare Workers serves `dist/` as it is, by `wrangler.jsonc`. `src/shared/headers.ts` writes the policy for scripts into `dist/_headers`, so a script that is added within a page still runs, and one from elsewhere does not.
