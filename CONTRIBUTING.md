# Contributing

Shared conventions for changes to this repository, for humans and coding agents
alike. The disclosure policy in [PUBLIC_DEVELOPMENT.md](PUBLIC_DEVELOPMENT.md)
outranks this file.

What the repository decides binds everyone who contributes: never on `main`,
the commit format, and the verification gates. What belongs to your own setup
(such as personal agent instructions, local settings, or a local ledger) stays
out of git via `.gitignore`. If a commit would require `git add -f`, stop —
something is filed in the wrong place.

## Issues

### Labels

Four categories. Assign at least one when you open an issue.

| Label         | The change                                           |
| ------------- | ---------------------------------------------------- |
| `bug`         | behaviour contradicts what it promises               |
| `enhancement` | behaviour that does not exist yet                    |
| `refactor`    | behaviour unchanged                                  |
| `chore`       | production code untouched — CI, tests, tooling, docs |

### Umbrella issues

An issue covering more than one change can serve as an umbrella: it holds the
shared analysis and unsettled questions (in an `Open` section), and concrete
implementation issues are split off from it with their own scope and
verification.

## Branches

Never work on `main`. Use one branch per issue or topic, cut from `origin/main`
after a fetch and named `<type>/<slug>`, where `<type>` is `ci`, `fix`, `feat`,
or `docs`.

Whether that branch lives in a second worktree or in your existing checkout is
up to your setup. A helper recipe is provided if you use worktrees in a
directory `.gitignore` covers (the `Justfile` names it):

```bash
just worktree-new <type> <slug>
```

It runs `git fetch origin`, `git worktree add`, and `just branch-check`. Run it
from the main checkout, and remove the worktree once the branch is merged.

## Verification

The code is always formatted with `cargo fmt --all`, as Go code is with `gofmt`,
and the examples with `rsfx fmt`. `just check` formats first every time;
`just fmt` formats alone. CI does not format and fails on unformatted code.

What each recipe runs:

- `just check` — formats, then runs `gates`.
- `just gates` — writes nothing: `cargo fmt --check`, `rsfx fmt --check` for
  `examples/`, `clippy` with warnings denied, `cargo test`, `cargo doc` with
  warnings denied, and `cargo deny`.
- `just ci` — runs `gates` (this is what CI runs).
- `just pre-push` — runs `branch-check`, `commit-msg-check`, then `ci`.

Report what was actually run; "I did not verify X" is a usable report, whereas
a green claim resting on a recipe nobody ran is not.

### Test tools

The tools are in the project from the start. Use them rather than writing
replacements by hand.

| For | Tool | How |
|---|---|---|
| Output compared with a stored copy | [insta](https://insta.rs) | `insta::assert_snapshot!` in a test; `cargo insta review` accepts a change |
| Speed | [Criterion](https://docs.rs/criterion) | a `bench_function` in `benches/`; `just bench` |
| Coverage | [cargo-llvm-cov](https://github.com/taiki-e/cargo-llvm-cov) | `just coverage` |

`just bench` and `just coverage` are not part of `just check`.

## Documentation

The documentation is the rustdoc, and nothing else: there is no `docs/`
directory, and a reader needs `cargo doc` and the code, no more. When two texts
disagree, the code wins, and after that the doc comment. `just check` builds
the docs with warnings denied, so a broken link fails it.

What goes where:

- **Crate doc** (`src/lib.rs`): what the crate is, a glossary of its words, one
  worked example from start to end, a map of modules, a diagram of the layers,
  and sections on Security, Compatibility, and Limitations.
- **Module doc** (`//!` at the top of each module): what the module is for, a
  flow diagram when helpful, the invariants it keeps, and what each of its
  errors means and how to fix it.
- **Binary doc** (`src/main.rs`): the commands with examples, the output
  format, and the exit codes. A crate with no `src/lib.rs` keeps the crate
  doc's sections here too.

Diagrams are ASCII in a ` ```text ` block so they read the same in source and
in `cargo doc`. Write about this crate only: no in-progress task state, no
details of other projects, and no private context.

Five rules for writing documentation prose:

1. **State a rule once, where the thing it constrains is defined.** Everywhere
   else, link to that statement and write only what the local site adds.
2. **Do not write the state of the tree where nothing maintains it.** Avoid
   clauses like "not yet" or "the only caller" that silently go stale.
3. **A number describing a list belongs in the file holding the list, or
   nowhere.** Point at the list instead of duplicating its count.
4. **A sentence recording why a rule changed stays** if deleting it would let
   somebody repeat the mistake; otherwise it belongs in the commit message.
5. **Use the established technical term for a concept.** This also applies to
   diagnostics and to names in the code. If there is no such term, describe the
   concept in a plain sentence instead of coining one.

## Commit format

```text
<subject: what changed, one line>

<prose: the problem, why this change and not an alternative, what it cost>

Verified: <the recipes actually run, and their outcome>

Refs #<issue>
```

- No AI attribution of any kind — no `Co-Authored-By`, no "Generated with", no
  `Signed-off-by`. `just commit-msg-check` checks for them.
- Commit formatted code. When a new `rustfmt` reformats untouched files, commit
  that reformatting separately.
- Update `CHANGELOG.md` under `## [Unreleased]` as its own commit when
  appropriate.
- Never commit local working notes or agent state (see `.gitignore`).
- Avoid CI skip keywords in commit messages and pull request titles, as a PR
  title reaches `main`'s merge commit and leaves required checks pending.

## Pull requests

Before opening or updating a pull request, run `git fetch origin` and
`just pre-push`.

The pull request body should record what changed, what was verified (or not
verified), and what is deliberately out of scope, under the disclosure policy
in [PUBLIC_DEVELOPMENT.md](PUBLIC_DEVELOPMENT.md).
