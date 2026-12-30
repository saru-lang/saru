# The toolchain

`saru` is one program. `saru` without arguments lists its commands with all flags.

| Command | What it does |
| --- | --- |
| `saru check DIR` | Proves a package with all modules in it, and names the directories that hold a program or a package of their own |
| `saru test DIR` | Proves a package and runs the tests in its `tests/`, which start the program and look at it from outside, and at its memory. With `--program FILE` they start that file, such as one that was downloaded |
| `saru doc guide [PAGE]` | Prints the guide to the language, which is for agents |
| `saru doc std` | Lists the modules of the standard library, and `saru doc std::uuid` shows one |
| `saru doc DIR [MODULE]` | Lists what others can use of a package, or of a module that it uses |
| `saru fmt DIR` | Gives its files the one order and layout that all Saru code has, and changes nothing else. A file that cannot be read stays as it is |
| `saru run DIR [ARGUMENTS]` | Proves a program, then runs it |
| `saru build -o FILE DIR` | Proves it, then writes an executable |
| `saru perf DIR [ARGUMENTS]` | Proves it, then shows which lines take the time, and which made copies because a `Shared` had other owners |
| `saru add PACKAGE` | Lets the package in the current directory use another one, such as `github.com/owner/name` |
| `saru remove PACKAGE` | Undoes that |
| `saru update [PACKAGE]` | Gives one package or all their newest versions |
| `saru pkg deps [PACKAGE]` | Shows the tree of packages, or who needs this one |

A directory with a file `main.sa` is a program, which begins at the `main` of that file. Where there is none, `run`, `build` and `perf` take the name of a function after `DIR`, as in `saru run examples/basics sort 3 1 2` in a clone of this repository.

## Packages

A package is a git repository, and a version of it is a tag such as `v1.2.0`. `saru.toml` names the packages that are used, and `saru.lock` holds a digest of the content of each. `add` and `update` check the package with the new versions first, and change nothing if that fails.

A package from elsewhere is proved again on the machine that uses it. It is held to what holds for all code in Saru: it reaches files, the network and other programs through the standard library only. It cannot call the system by itself, and cannot bring code in C.

## The cache

Proofs and the programs of `saru run` and `saru test` are kept in one place for all packages and worktrees, so a second worktree proves only what differs and takes no room of its own. That place is `saru` in the cache directory of the user, such as `~/Library/Caches` or `~/.cache`, or what `SARU_CACHE` names. A proof counts only for the version of the prover that found it, since another one may take more steps, so the first check after an update of saru proves all of a package again. Every claim about the code has its proof there or is searched anew, and the kernel checks each proof that is found. A search can prove more than these, the ranges that the numbers of a loop stay in, to try a claim with them. If the claim turns out to hold without them, later checks leave them out and count fewer claims, so numbers of two versions compare only from an empty cache. `saru test` takes a program or the tests as they were built if all is the same that they were made from: their sources, those of every package that they need, and saru with its library. So a second run only runs the tests. What nobody has used for 30 days is removed. All of it can be deleted at any time, and costs only the time to prove again.

## The processors

A check proves on half of the processors. `GOMAXPROCS=2 saru check DIR` keeps it to two in all, which helps when several checks run at once.
