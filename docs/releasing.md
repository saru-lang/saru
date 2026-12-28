# Releasing

All steps are about one commit, the one that gets the tag. A commit that is added on the way has to pass them as well.

1. **Try the language, if users see a change.** An agent that has never seen Saru writes a program of middle size with the build of that commit, from `saru doc guide` and `saru doc` alone. Note how often it ran `check`, what it stumbled over and whether it chose fast algorithms. What is the fault of the guide or of a message is repaired before the tag.
2. **Prove what uses Saru.** [jiku](https://github.com/saru-lang/jiku) and [postgres](https://github.com/saru-lang/postgres) are proved with that build from an empty cache. No claim that was proved before is lost, and their tests pass. The workflow Packages does this in two minutes, and takes branches of theirs where the version breaks what they have on `main`:

   ```sh
   gh workflow run packages.yml -f saru=<commit> -f jiku=<ref> -f postgres=<ref>
   ```

3. **Merge the notes**, `docs/releases/vX.md`. They begin with what the version is about, then what to change in one's code, then what was wrong, then what is new. The workflow Release fails without them.
4. **Wait for the workflows on that very commit.** CI, Proofs and macOS run by themselves on `main`. Two are started by hand:

   ```sh
   gh workflow run random.yml                               # random programs and the mutants
   gh workflow run speed.yml -f new=main -f old=<last tag>
   ```

   What Speed finds slower on both processors is repaired, or has its reason in the notes.

   GitHub may have no machine with macOS for hours. The same tests on a Mac count as well, when all of them have passed for this commit and it is said there:

   ```sh
   go test -c -o toolchain.test ./pkg/toolchain && cd pkg/toolchain
   OWN_TARGET=1 PROGRAMS=20 TESTS=language,library,examples,runs ../../toolchain.test
   gh api repos/saru-lang/saru/statuses/<commit> -f state=success -f context="macOS by hand" -f description="<Mac and macOS>"
   ```
5. **Set the tag.** The workflow Release builds a draft, tries it on three systems and publishes it. When the job for macOS gets no machine, do its steps on a Mac with the archive of the draft, and then the step of `publish` by hand.

   ```sh
   git tag -a vX -m "Saru X" <commit> && git push origin vX
   ```

6. **Update the tap.** `Formula/saru.rb` in [homebrew-tap](https://github.com/saru-lang/homebrew-tap) gets the version and the three sums from `checksums.txt` of the release. Then `brew upgrade saru-lang/tap/saru` and `brew test saru-lang/tap/saru`.
7. **Publish the site** from the tagged commit, in `site/`: `npm ci && npm run build`, then `npx wrangler deploy`. Every page answers with 200.
8. **Tell those who use Saru**: jiku and postgres.

## A patch

A patch goes from a branch `v0.N`, which begins at the last tag and has the repairs alone. They come to it by a pull request, whose checks are CI and Proofs. The other workflows are started for the branch by hand, macOS and random programs with `--ref v0.N` and Speed with `new=v0.N`. The notes of the patch come to `main` as well.
