# rsfx — pointers for coding agents

- Project overview and license: [README.md](README.md)
- Disclosure policy — read before anything ships:
  [PUBLIC_DEVELOPMENT.md](PUBLIC_DEVELOPMENT.md)
- Issue, branch, verification, documentation, and commit conventions:
  [CONTRIBUTING.md](CONTRIBUTING.md)
- Security reports: [SECURITY.md](SECURITY.md)
- Local safety boundary: coding agents do not run `git push`, `cargo publish`,
  or open pull requests; complete local verification (`just check` /
  `just pre-push`) and hand remote operations to the maintainer.
- Local decision ledger (optional, untracked): if a local ledger exists in the
  gitignored directory, use `hogback brief` to check active design notes; it is
  never committed.
- Documentation lives in RustDoc only (`cargo doc`), with no `docs/` directory
  ([CONTRIBUTING.md](CONTRIBUTING.md#documentation)).
- Never work on `main`; use a topic branch (`just worktree-new <type> <slug>`)
  and keep `just check` green ([CONTRIBUTING.md](CONTRIBUTING.md#verification)).
- Use the configured test tools (`insta`, `Criterion`, `cargo-llvm-cov`) rather
  than hand-rolled equivalents ([CONTRIBUTING.md](CONTRIBUTING.md#test-tools)).
