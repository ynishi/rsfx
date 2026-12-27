# Public development and information boundaries

rsfx develops in public wherever the information is ours to disclose. This
document defines what may cross from private planning into public issues, pull
requests, code, and documentation, and serves as the publication check for
human and AI contributors alike.

This policy is about **information visibility**. Licensing is a separate
decision — see the [README](README.md#license), and
[Third-party material](#third-party-material) for files brought in from
elsewhere.

An outcome under this policy is never permission to act. ALLOW means a piece of
information may appear in a public artifact; it says nothing about whether a
push, publish, or release may happen, or who may run it.

Two neighbouring sections pick up where this one stops:
[SECURITY.md](SECURITY.md) for vulnerability reports, and
[After a disclosure](#after-a-disclosure) for the case where protected content
is already published — where removing it is no longer the remedy.

## Default

Design choices, roadmaps, code, and implementation plans are public by default
when rsfx can decide their disclosure without exposing information entrusted to
us by someone else.

Private does not mean "important." It means that another person or organisation
has not agreed to publication, or that disclosure would expose credentials,
private local records, or an unresolved security issue.

Examples include private repositories and conversations, third-party
confidential or NDA material, personal data, access credentials, and non-public
security reports. These inputs may inform public work, but their protected
contents do not cross the publication boundary.

## Classification

Publication review uses three outcomes. Confidentiality and public-document
quality are deliberately separate: an opaque reference is not automatically a
leak, but it may still make a public artifact incomplete.

### ALLOW

The following may appear in public issues, pull requests, commits, code
comments, and documentation:

- public code, roadmaps, design alternatives, and decisions;
- an internal task identifier;
- a plain internal issue URL, without credentials or access-bearing query
  parameters;
- public-safe task bookkeeping and summaries;
- an anonymised statement of a need, such as "users need this capability";
- facts that can be supported by public sources or by the public repository.

An internal identifier or plain URL **is not a leak by itself**. Its presence
does not make the surrounding artifact private.

Anonymising a source must not invent evidence. Do not turn one request into
"multiple users," or state any other count, unless that count is both accurate
and safe to disclose.

### WARN

The following are allowed to exist. They are worth correcting because a
self-contained explanation makes the design easier to understand and maintain,
not because they are disclosures:

- the problem, requirement, acceptance criteria, or design rationale exists only
  in an internal note or issue;
- an internal link is the sole explanation for a public code change;
- a copied planning note has not been rewritten as a self-contained public
  explanation.

A WARN is not a leak, a security incident, or a publication blocker. On a
best-effort basis, add the public problem, constraints, and decision rationale
before pushing the change; the internal reference may remain as supplemental
provenance.

Do not build an elaborate guard to guarantee that no WARN is ever published.
Find and improve these cases as ordinary documentation work.

### BLOCK

The following must not be copied into a public artifact:

- the body, comments, patches, attachments, or screenshots of a private issue
  or private repository unless each disclosed part has independently been
  cleared for publication;
- link text that itself reveals protected information, even when the plain URL
  would have been allowed;
- contributor or third-party identity, private conversation, private asset, or
  identifying account data without permission;
- contract, NDA, or other third-party-confidential material;
- credentials, session material, signed URLs, API keys, or URLs containing
  access-bearing tokens;
- non-public vulnerability details before coordinated disclosure;
- measurements taken on a private machine or from private records — counts,
  durations, rates, or sizes of private repositories/logs — without public
  reproducibility (see [Measurements](#measurements)).

If a BLOCK item is found **before** publication, remove or redact the protected
content and carry on; nothing else is owed. If it is found **after**, removal
is no longer the remedy on its own — see [After a disclosure](#after-a-disclosure).
Do not classify an allowed internal identifier or plain URL as an incident.

That content of the same kind is already in the repository is never a reason to
add more of it, and never a reason to keep what a review has flagged.

## Measurements

How a requirement was arrived at is public by default. What was measured on a
private machine or private codebase to check it stays out by default.

A number is evidence only when a reader can tell what it is a number of: the
conditions, the limits, and a way to reproduce it (public data, or a test in
this repository). Supplying the conditions for a private run means publishing
the private records themselves, which is a separate decision — not one made
while writing an issue, a changelog entry, or a commit message.

Public documents state what the program does, without figures from private
runs. When an example is needed, use one that a test in this repository
produces.

## Third-party material

The boundary above is about information. A file asks a second question: whether
this repository may redistribute it at all.

Committing a file redistributes it as part of this repository. Its licence
terms must permit redistribution, and every required licence, copyright,
attribution, and notice must be preserved. A file can be freely downloadable
and still not freely redistributable, and a fixture fetched at test time
becomes redistribution the moment someone commits it.

Before adding a file that did not originate here, state where it came from,
under what terms it is distributed, and which notices must accompany it, beside
the file or in the script that produces it. If these cannot be stated, do not
commit it: generate an equivalent, or fetch it at build time and leave it
untracked.

## After a disclosure

Once protected content has been published, it has been disclosed. Deleting the
commit, force-pushing over it, or making the repository private does not undo
that. What follows is an incident, not an edit.

The first question is whether the exposed thing can be **invalidated**.

**It can** — credentials, tokens, signed URLs, session material. Revoke or
rotate before touching history. Once rotated, rewriting history is a tidiness
decision rather than a containment one (forks, clones, caches, and package
registries may retain copies; `cargo yank` is not deletion).

**It cannot** — personal data, private conversations, third-party confidential
material, or an unpatched vulnerability. Nothing can be rotated, so establish
what was exposed, over what window, and how far it could have travelled, then
meet the obligations the content carries:

- **Personal data**: determine applicable legal and notification obligations
  for the affected individuals and authorities, and document the breach.
- **Third-party confidential material**: notify and handle according to the
  obligation owed to its owner.
- **An unpatched vulnerability**: follow [SECURITY.md](SECURITY.md).

Removal still happens as mitigation evidence, not as the sole resolution. Write
down the exposure window, reach, and takedowns attempted. A coding agent that
finds an already-published disclosure reports only the path and kind to the
maintainer in private — never the secret content — and does not open a public
issue or mention it in commits or changelogs on its own.

## Internal references

Internal tracking and public explanation serve different purposes and may
coexist.

```text
Allowed:
  Internal tracking: TASK-123
  Related internal issue: https://tracker.example/TASK-123

Incomplete but not a leak:
  Implements https://tracker.example/TASK-123

Blocked:
  Private repo / user quote in TASK-123: "verbatim private message"
  https://tracker.example/TASK-123?access_token=...
```

Use an internal reference as a provenance pointer, never as the only readable
source of the public change.

## From private evidence to public work

When design work begins with private context (local experiments, private
dogfooding, or private notes), convert it at a publication gate into a
self-contained public artifact rather than sanitising a private plan:

```text
Private evidence
    -> public-safe issue draft
    -> public implementation issue
    -> code / pull request
    -> current contract in code documentation
```

Its minimum output is: (1) the problem, (2) public evidence or an anonymised
need, (3) the desired outcome, (4) public constraints, (5) open questions, and
(6) relevant locations in the public repository.

## Role of each public artifact

- **Issue:** explore the problem, alternatives, and trade-offs, and record the
  accepted scope and criteria (see [CONTRIBUTING.md](CONTRIBUTING.md#issues)
  for labels and umbrella issues).
- **Pull request and commit:** record the implementation delta and chronology.
- **Code documentation:** state the current contract and invariants (see
  [CONTRIBUTING.md](CONTRIBUTING.md#documentation)).

Public work should be understandable from these artifacts without access to an
internal system.

## Agent publication check

Before producing a public-facing artifact, check in this order:

1. **BLOCK:** Does the draft contain private repository/issue content,
   protected third-party material, credentials, token-bearing URLs, non-public
   security details, or private measurements?
2. **WARN:** Can a reader understand the problem, constraints, and decision
   without opening an internal system?
3. **ALLOW:** Keep internal IDs and plain URLs when they add useful provenance;
   do not report them as leaks merely because they are internal.
4. **Redistribution:** Does the change commit a file that originated elsewhere?
   Verify licence and notices under
   [Third-party material](#third-party-material).

If a BLOCK item is already published, stop applying this check and follow
[After a disclosure](#after-a-disclosure).
