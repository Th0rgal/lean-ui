# Contributing to `lean-ui`

_Layer 1: GPU-accelerated native UI engine written in Lean 4 (plus small C shims for the system libraries)_

## Start here

| What you need | Where to go |
| --- | --- |
| Available work | Check [contribution targets](ROADMAP.md) and [unassigned help-wanted issues](https://github.com/Th0rgal/lean-ui/issues?q=is%3Aissue+is%3Aopen+no%3Aassignee+label%3A%22help+wanted%22). Each issue should name the problem, a contact and one way to verify the result. |
| Claimed work | Check [open PRs, including drafts](https://github.com/Th0rgal/lean-ui/pulls) and the owner or claim comment on the issue. Claim a target by commenting on its issue with a branch or draft PR; a maintainer can assign the issue. |
| Needs a maintainer decision | Use the existing [question queue](https://github.com/Th0rgal/lean-ui/issues?q=is%3Aissue+is%3Aopen+label%3Aquestion). Link the PR, state the decision needed and identify who can make it. |

GitHub applies PR triage labels automatically. For a fixture or measurement, give the reviewer the input, command and observed result. Changes to proof assumptions, acceptance criteria or trusted code follow the protected review lane below. Cite the commit reviewed; identify agent-assisted reviews when posting with a maintainer account.

The PR owner follows the change through its consumer check. When a job or reviewer is pending, link it on the PR with one owner and the next action. Reuse that handoff if an agent stops or a provider cools down.

For a rendering change, replay the affected scene through the CPU reference and the target graphics backend. Link the golden comparison and record the renderer, scale and device. For input or layout changes, record the affected interaction in a consuming app.

## PR Lanes, Warm Cache & Controlled Spec Evolution

### Local verification

Set up the machine once (Ubuntu / Debian; `--contributor` adds what `pr-verify` needs) and run the
same checks the PR gate runs:

```bash
scripts/setup-ubuntu.sh --contributor
turbo-lean --json audit-spec --require-nonempty lean/LeanUI/Spec/*.lean   # "ok": true
turbo-lean pr-verify --project-dir lean --base origin/main
```

`pr-verify` needs, and `scripts/setup-ubuntu.sh --contributor` checks:

- **Git 2.46 or newer.** Ubuntu 24.04 ships 2.43, so the script adds `ppa:git-core/ppa`. Elsewhere,
  point `TURBO_LEAN_GIT` at a newer `git`.
- **Expected warning.** With a Git older than 2.46, `audit-spec` prints `trusted Git unavailable ...
  edit-locality is disabled` and still reports `"ok": true`; the warning goes away with a newer Git.
- **`bwrap`** (the `bubblewrap` package), for its sandbox. On Ubuntu 24.04 unprivileged user
  namespaces may also need `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`.
- **Run from a git checkout.** `--base` defaults to `HEAD`, which compares the tree with itself;
  pass `--base origin/main` (or `upstream/main` on a fork) to check what your branch changes.
- **`--project-dir lean`.** turbo-lean reads the nearest `turbo-lean.toml` walking up from it, so
  `lean/turbo-lean.toml` is the one in force there and the root `turbo-lean.toml` is not read. The
  generator therefore writes into it the FFI allow-list, `[project] exclude` and a verbatim copy of the root
  `[verify]` table (repository-root-relative `protected_paths`). Edit `[verify]` in the root file, then run
  `python3 scripts/gen_turbo_lean_ffi.py`; `--check` (CI) fails when the two differ.

The first run compiles from scratch (about 1 to 2 minutes). `turbo-lean cache pull --project-dir lean`
can hydrate prebuilt modules, but only when your `turbo-lean` is the version CI pins; with another
version it reports `0 modules` and does nothing harmful. On a clean checkout the gate passes.
`lean/LeanUI/FFI.lean` (only `@[extern]` bindings) is excluded from the statement gate in
`lean/turbo-lean.toml`, because that gate rejects every `@[extern]` even when it is allow-listed;
`scripts/gen_turbo_lean_ffi.py --check` covers the file instead (a comment-aware lexer plus an allow-list of
statements: only `namespace`, `end`, `open` and `@[extern "sym"]` + `opaque` bindings pass). Because the file
is not seen by the statement gate, `lean/LeanUI/FFI.lean` is itself a protected path, so every edit to it
goes through the `tier:spec-or-tcb-delta` lane and a human review.

### Three Automatic PR Lanes

`.github/workflows/triage.yml` and `turbo-lean pr-verify` classify every pull request deterministically against base-pinned `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml):

| PR Lane | What It Touches | Verification & Merge Path |
| :--- | :--- | :--- |
| **`tier:docs-only`** | Markdown & prose (`*.md`, `docs/**`, `ROADMAP.md`) outside `TRUSTED.md` | `<10s` docs fast-pass → fast-track squash merge |
| **`tier:mechanical-only`** | Proofs, optimizations, tests, or non-TCB code (`0` protected paths, `0` spec statement edits, within anti-slop bounds) | Full mechanical verification (`0 sorryAx`, standard axioms only, no `maxHeartbeats` bumps) → **auto-merge** (trusted) or **`ready:fast-track`** 1-click merge (forks) |
| **`tier:spec-or-tcb-delta`** | Any path in `protected_paths` (`Spec*`, `Kernel.lean`, `FFI.lean`, `TRUSTED.md`, C shims, build/CI config) or any edited theorem statement | Full audit + **30-Second Human Spec Brief** + `@Th0rgal` / `CODEOWNERS` review (never auto-merged) |

### Contribution Rules

1. **One idea per PR**: Keep diffs small, focused, and easy to verify (prefer net line deletions and reuse existing lemmas). Check [`ROADMAP.md`](ROADMAP.md) first to avoid overlapping active tracks.
2. **Sanctuary of specifications**: Do **not** modify executable specifications, theorem statements, or `protected_paths` inside a proof-golf, bugfix-test, or performance PR.
3. **Strict axiom & anti-slop hygiene**: Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) unless explicitly documented in the repository TCB. No `sorry`, `admit`, unapproved `native_decide`, linter suppressions, or `set_option maxHeartbeats` / `maxRecDepth` escalations. PRs exceeding `+400` net LOC or `12` non-doc files are flagged `warn:anti-slop` for manual review.
4. **AI-assisted & autonomous PRs**: Welcome on the exact same mechanical bar. Run the local verification above, keep diffs tight, and never submit unverified proof dumps. Read [`AGENTS.md`](AGENTS.md) first: it has the build, render and test commands.

### Controlled Specification & TCB Changes (`tier:spec-or-tcb-delta`)

When a PR legitimately needs to edit a specification or protected TCB file, state one of three reasons in the PR body and include a **30-Second Spec Brief**:

- `spec:bug-gap` — closes a real bug or missing invariant gap in prior specifications.
- `spec:simplify` — simplifies or clarifies specifications without weakening guarantees.
- `spec:relax-constraint` — relaxes an overly rigid constraint that blocked proof while preserving all bug-catching properties (existing mutant/negative tests stay green).

```markdown
### Spec Brief
- **Reason**: `spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`
- **Property & concrete harm prevented**: <1 plain-English sentence>
- **Assumptions & out-of-scope**: <plain-English boundary>
- **Positive witness**: <reachable domain trace or test>
```
