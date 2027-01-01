
# The code is always formatted, as Go code is by gofmt: `check` formats all of it
# and then runs `gates`. CI and `pre-push` run `ci`, which writes nothing and
# fails on code that was committed unformatted. A gate added to `gates` is
# picked up by all three without a second edit.

set shell := ["bash", "-euo", "pipefail", "-c"]

default:
    @just --list

# Run this while working: format everything, then every gate.
check: fmt gates

# Everything that does not depend on the branch's history; writes nothing.
gates: rust-fmt-check rsfx-fmt-check rust-clippy rust-test rust-doc deny

# What CI runs.
ci: gates

# Format all the code in place, the examples with `rsfx fmt`.
fmt:
    cargo fmt --all
    cargo run --quiet -- fmt examples/*.rsfx examples/*/main.rsfx

rust-fmt-check:
    cargo fmt --all -- --check

# The other files of an example are the modules of its `main.rsfx`.
rsfx-fmt-check:
    cargo run --quiet -- fmt --check examples/*.rsfx examples/*/main.rsfx

rust-clippy:
    cargo clippy --workspace --all-targets -- -D warnings

rust-test:
    cargo test --workspace

# The rustdoc is the documentation, so a warning in it (a broken link) fails.
rust-doc:
    RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps

deny:
    cargo deny check

# The tests that need the real Verus, against the release pinned in `mise.toml`.
# Not part of `check`; CI runs it in a job of its own. Verus runs on a Rust
# toolchain of its own, which its `version.json` names; `rsfx` is still built
# with the one of `rust-toolchain.toml`.
verus-test:
    #!/usr/bin/env bash
    set -euo pipefail
    mise install github:verus-lang/verus
    verus="$(mise where github:verus-lang/verus)"
    toolchain="$(sed -nE 's/.*"toolchain": *"([^" ]+).*/\1/p' "$verus/version.json")"
    if [ -z "$toolchain" ]; then
        echo "verus-test: no toolchain in $verus/version.json" >&2
        exit 1
    fi
    rustup toolchain install "$toolchain" --profile minimal --no-self-update
    PATH="$verus:$PATH" cargo test --test verus -- --ignored

# Write the table of targets anew, after `rust-toolchain.toml` names another rustc.
targets:
    RSFX_WRITE_TARGETS=1 cargo test --test targets

# Benchmarks (Criterion, `benches/`). Not part of `check`: a run takes minutes.
bench:
    cargo bench --workspace

# Line coverage of the tests; needs cargo-llvm-cov. Not part of `check`. It
# fails with "no coverage data found" until a test runs some code of the crate.
coverage:
    cargo llvm-cov --workspace

# Serve the documentation site locally with drafts and live reload.
site-serve:
    cd site && HUGO_ENVIRONMENT=development hugo server --buildDrafts

# Build the documentation site into site/public.
site-build $base_url="":
    #!/usr/bin/env bash
    set -euo pipefail
    cd site
    export HUGO_ENVIRONMENT=production
    if [ -n "$base_url" ]; then
        hugo --gc --minify --baseURL "$base_url"
    else
        hugo --gc --minify
    fi

# One worktree per issue, cut from a freshly fetched origin/main.
worktree-new type slug:
    git fetch origin
    git worktree add .worktrees/{{slug}} -b {{type}}/{{slug}} origin/main
    cd .worktrees/{{slug}} && just branch-check

# Refuses main, and a branch that does not contain origin/main.
branch-check:
    #!/usr/bin/env bash
    set -euo pipefail
    branch="$(git rev-parse --abbrev-ref HEAD)"
    if [ "$branch" = "main" ]; then
        echo "branch-check: on main; cut a branch with 'just worktree-new'" >&2
        exit 1
    fi
    if git rev-parse --verify --quiet origin/main >/dev/null; then
        git merge-base --is-ancestor origin/main HEAD || {
            echo "branch-check: $branch does not contain origin/main; rebase or recut" >&2
            exit 1
        }
    fi
    echo "branch-check: $branch ok"

# Commit messages on this branch carry no AI attribution (CONTRIBUTING.md).
commit-msg-check:
    #!/usr/bin/env bash
    set -euo pipefail
    range="origin/main..HEAD"
    git rev-parse --verify --quiet origin/main >/dev/null || range="HEAD"
    if git log --format=%B "$range" | grep -inE '^(co-authored-by|signed-off-by):|generated with'; then
        echo "commit-msg-check: attribution lines found in $range" >&2
        exit 1
    fi
    echo "commit-msg-check: $range ok"

# The gate before a hand-over: run it after the last commit, over the tree
# that is actually handed over.
pre-push: branch-check commit-msg-check ci


