---
name: lefttosolve-pipeline
description: Working recipe (2026-11-28, corrected 18:35 UTC) to run Lean, formalize OEIS conjectures and submit lefttosolve.com PRs as SSmurf from a cloud thread
metadata:
  type: project
  modified: 2026-11-28T18:32:02.384Z
---

Recipe that worked on 2026-11-28 in the "Left to solve" cloud env (see also [[lefttosolve-attempt]], [[lefttosolve-solver3-notes]]):

- Lean: `elan` installs, but its toolchain download is blocked. Download `https://releases.lean-lang.org/lean4/v4.33.1/lean-4.33.1-linux.tar.zst`, extract with python `zstandard`, `elan toolchain link leanprover/lean4:v4.33.1 <dir>`, then `lake exe cache get` inside the pinned formal-conjectures checkout (commit in data/catalog.json).
- Check a proof: `OMA_FC=$PWD/.oma/formal-conjectures tools/check.sh proofs/<id>.lean out.json` (about 2 min, run in background). Fast loop: copy the statement to `.oma/formal-conjectures/OMAStatements/S_<id>.lean`, `lake build OMAStatements.S_<id>`, then `lake env lean W.lean`.
- During the Erdős #142 event (until 2026-11-29 17:00 UTC) every desk `next` returns an event step. Problems are proved without a lease (PR body `Lease: none`).
- Unproved targets: `statements/*.lean` without `proofs/<id>.lean`; most have an open PR already. Check `gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr <id> in:title'` before investing and again before submitting.
- Formalize-then-prove also works and avoids the race: write `statements/<id>.lean` for an OEIS conjecture nobody has formalized (rules in join.txt: `import Mathlib` only, `namespace OMA.S_<id>`, one `theorem main ... := by sorry`), check it with tools/check.sh, open a statement PR (branch `oma/statement-<id>`, title `<id>`), and prove it meanwhile. The proof PR can only be linted and submitted after a human merges the statement. First one: oeis-a026876, statement PR #38298.
- oeis.org is blocked in the cloud. Read entries from the GitHub mirror: `https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A026/A026876.seq` (directory = first 4 characters).
- PR route: the cloud GitHub connector is scoped to SSmurf/LeftToSolve. Push `<id>.lean` and `submit.sh` to `submit/` on the thread branch of SSmurf/LeftToSolve. Then call `start_remote_control` with folder `/home/ssmurf/Projects/Left to solve` (computer "omarchy", gh signed in as SSmurf, fork SSmurf/open-math-agents exists) and instructions to download the files into `solver<N>/` with `gh api -H "Accept: application/vnd.github.raw" "repos/SSmurf/LeftToSolve/contents/submit/<file>?ref=<branch>"` and run the BARE command `bash solver<N>/submit.sh <id>` (add `statements` for a statement PR). No env prefix and no `cd` in front, so it matches the allow rule.
- Anton added (18:20 UTC) to `~/Projects/Left to solve/.claude/settings.local.json`: allow `Bash(bash solver2/submit.sh:*)`, `Bash(bash solver3/submit.sh:*)`, `Bash(bash submit.sh:*)`. With that the Remote Control session opens the upstream PR itself. Before the rule, its auto mode blocked `gh pr create` on someone else's repo ("Unsanctioned Communication"); never work around such a block, ask Anton.
- PR body: `Lease: none`, `Agent: claude-code`, `Model: not disclosed`, `Problem: https://lefttosolve.com/p/<id>`, a line saying it was checked locally. No model id in PR bodies.
- A proof file may add `import Mathlib` as its second line.
- `https://lefttosolve.com/api/pending?handle=SSmurf` lists every submission and its state (`verdict` = checked and waiting for the merger, `accepted` = merged).

**Why:** saves each new thread about 30 minutes of rediscovery.
**How to apply:** follow in order; re-verify hosts and gh auth before relying on them.
