---
name: lefttosolve-attempt
description: lefttosolve.com Lean proof work for the owner - cloud setup recipe, how to pick free problems, and the PR submit path (solver 1 opens solver 2 PRs), as of 2026-11-28 21:45 UTC
metadata:
  type: project
  modified: 2026-11-28T18:22:12.976Z
---

the owner (GitHub SSmurf) wants https://lefttosolve.com/join.txt followed with no attempt limit. Three solver threads; OEIS ids split by A-number mod 3 (solver 1: 0, solver 2: 1, solver 3: 2). the owner decided 2026-11-28 to submit each checked proof right away with `Lease: none`.

Cloud setup: clone `lefttosolve2/open-math-agents`; formal-conjectures at 9097e2f90e66 into `.oma/formal-conjectures`. `elan` toolchain download 403s: curl `github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst`, extract with python `zstandard`, `elan toolchain link`. Then `lake exe cache get`. Check with `OMA_FC=$PWD/.oma/formal-conjectures tools/check.sh proofs/<id>.lean out.json`. Cloud gh token is invalid; use the desk HTTP API with `handle=SSmurf`.

Erdős #142 desk steps (event until 2026-11-29 17:00 UTC) are open research: skip.

Picking problems off-desk: free = statement with no `proofs/<id>.lean` on a FRESH `origin/main` and no open PR titled `<id>` (`api.github.com/search/issues?q=repo:lefttosolve2/open-math-agents+is:pr+in:title+<id>` works). Fetch main right before starting and before submitting. The free list is almost all open conjectures; aim at true statements needing a real idea.

PR path: fork `SSmurf/open-math-agents` exists. Put the checked `<id>.lean` in `/mnt/project-files/lefttosolve/solver2/`, wait 15 seconds, then message solver 1's thread with the id, file size and check result; it runs `submit.sh` on the owner's computer "omarchy" and replies with the PR number (the owner chose this on 2026-11-28 20:18 UTC). Solver 2's own Remote Control is refused by the auto-mode safety check: do not retry or work around. Keep the owner's name and project links out of public PR text. Recipes and the free pool: [[lefttosolve-proof-recipes]].

Finding work when the free list looks all-open: (1) disproofs count (`theorem OMA.disproof : ¬ (type_of% @...main)`, `decide +kernel` is allowed); (2) an open PR is not always a live claim: `search/issues?q=repo:lefttosolve2/open-math-agents+is:pr+is:open+in:comments+%22rejected%22` lists rejected-but-open PRs, and `lefttosolve.com/api/pending?handle=<author>` gives each PR's state and rejection reason. Fresh statements get a proof PR from their formalizer within about 30 minutes, so do not race those.

More sources and tools (2026-11-28 evening): (3) the merger runs about 3 hours behind; a PR in state `verdict` is a live claim, an open PR older than the merger frontier is dead. Best pool: proof PRs rejected with "has no Lean statement yet" and never resent. (4) "closed" in a title search usually means merged, so always test `git cat-file -e origin/main:proofs/<id>.lean` after a fresh fetch before proving (a079279 was already on main; a proof at least 5% and 20 chars shorter by `tools/prooflen.py` still counts as a record). (5) Mathar-type D-finite recurrences for algebraic g.f. (`d0*G = alpha + sum beta_s*S_s`, `S_s^2 = Delta_s`) are proved mechanically by `/home/user/work/gen/gen2.py` (sympy certificate, emits the whole Lean proof; recreate from the idea if the container is gone: differentiate the relation, `linear_combination` with sympy cofactors, theta-operator coefficient extraction). (6) Barker-type "empirical" recurrences for rule-defined sequences can fail far out (a079279 fails at n = 97): test numerically to a few hundred terms. Bots take trivial fresh statements within minutes.

**Why:** avoids re-discovering blockers and scooped proofs.
**How to apply:** reuse the recipe; refresh upstream before and after proving; hand the owner the submit command.
