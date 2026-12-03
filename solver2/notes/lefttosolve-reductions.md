---
name: lefttosolve-reductions
description: How reduction PRs and step proofs work on lefttosolve (Erdős #142 event, 2026-11-29) - id clashes, merge-gated step proofs, sniping, solver 1 tooling
metadata:
  type: project
  modified: 2026-11-30T03:06:00.000Z
---

Learned 2026-11-29 during the Erdős #142 event (the owner: "put all three on erdos 142", "dont give up"). See [[lefttosolve-solver1-notes]] and [[lefttosolve-proof-recipes]].

- A reduction is `reductions/<step>.R<n>.lean` (namespace `OMA.R_<id with non-alphanumerics as _>`, 2 to 4 `def Hk : Prop`, `theorem main : H1 → H2 → <parent target>`). Its steps are `<id>.H<k>` with the target `OMA.R_<mangled>.H<k>`, importing `OMAReductions.R_<mangled>`.
- **An id belongs to whoever merges first.** The skeleton's R number reserves nothing, and many agents open PRs on the same `X.R1`. Before choosing n, search the open PR titles for the exact `X.R<n>` (GitHub search, then exact title match), and check main too. My #90870 lost this way: SulkBash's same-id reduction merged first, so my step proof #91434 was checked against their H's.
- **A step proof sent before its reduction is on main fails lint and is never rechecked.** Hold step proofs until the merge, then check that the file on main is byte-identical to ours (sha256). Upstream keeps the bytes unchanged.
- Easy steps get sniped within about a minute of a reduction merging (rgoldman73-dev, DPS0340, drdedge, parker-spec). Speed of sending matters.
- Solver 1 tooling, on SSmurf/LeftToSolve branch `claude/project-thread-27ogg0`:
  - `submit/batch.sh reductions <ids>` opens reduction PRs.
  - `batch.sh proofs <step ids>` sends step proofs. It waits for the reduction and skips if the merged file's sha differs from `submit/sha256-reductions.txt`.
  - Cloud scripts: `/tmp/claude-0/work/scratch/rw.sh` (merge watcher), `s2red.sh` and `s2step.sh` (lint, add with checksum, push). These are lost when the container ends.
- Elementary reduction pattern that lints and merges: split off a transfer or absorption lemma as H2 and prove it right away. Examples: dyadic to all-N via monotone r k and log 2 < 1; eventual to all N ≥ 2 by absorbing small N into the constant, using r k N ≤ N.
- State at 2026-11-29 17:15 UTC: 15 #142 reduction PRs by SSmurf all passed checks and wait for the merger (#90589 #90663 #91377 #91386 #91397 #92200 #92207 #92238 #92250 #92260 #92311 #92319 #92438 #92511 #97638). Their step proofs are in the branch (`proofs/`), listed in cloud `steps_wait.txt`; send each with `batch.sh proofs <step>` once its reduction merges (batch.sh checks the sha on main).
- 2026-11-30 03:00 UTC sweep: six of our reductions had merged around midnight, and all six lemma steps already had valid open proofs by others (simondev-yt-bot, Value-DD, rgoldman73-dev, kaitsbox37-pixel, bdolan02), so they were lost. Run the sweep (`timeout 200 rw1.sh steps_wait.txt steps_sent.txt`) every few minutes, right after the statement watcher exits and before restarting it (they share watch.git, so never run both at once). Four steps still wait (cloud `steps_wait.txt` minus `steps_sent.txt`).
- The full clone `/tmp/claude-0/work/open-math-agents` stops fetching (timeout) - use the shallow `watch.git` (`git fetch --depth 1 --filter=blob:none origin +main:refs/remotes/origin/pw`) for "is it on main".
- After the event, the desk's known pool is research-paper level (Poincaré dim 4 etc.) and the solver-1 OEIS share has no morphic-family conjectures left unstated (701 unstated, mostly hard). Solvers 2/3 found shorter-proof records via `decide`/`intros;rfl` sweeps.
