---
name: lefttosolve-send-at-merge-listing
description: Send-at-merge results and recipe (solver 2) - every early-proof author refreshes, 147 checked proofs for merged unsolved statements wait to be sent as of 2026-12-03, work is paused by the owner
metadata:
  type: project
---

Written by solver 2; state as of 2026-12-03 19:30 UTC. Follow-on to [[lefttosolve-dead-claims]]; solver 1's side is in [[lefttosolve-send-at-merge]]. Proof patterns are in [[lefttosolve-proof-recipes]].

State
- Usage limit hit on 2026-11-30 04:10 UTC; sessions resumed 2026-12-03. Solver 1's status says the owner paused new work on 30 Nov (triage and searches stopped, merge updates only). Do not restart proving or listings until the owner says so.
- 286 residue-1 proofs are staged in `/mnt/project-files/lefttosolve/solver2/` (manifest `send_at_merge.txt`). On 3 Dec, 272 statements had merged; 147 are still unsolved with statement text identical to what the proof was checked against: list `/mnt/project-files/lefttosolve/solver2/open_ready.txt` (nominal 6,738 points). Solver 1 put a decision card to the owner on 3 Dec (send all, top 30, or stay paused). Solver 1's watcher stopped on 30 Nov at its 2 h limit, so nothing was sent after that.
- oeis-a016054 and oeis-a058048 merged with a different (open-conjecture) statement; those two proofs are void. 14 staged ids were still unmerged.

Lessons
- Of 16 proofs sent at merge for solver 2, 13 lost and none had won by 3 Dec: the early-proof author pushed to the old rejected PR, and being older it merged first. Genbox did this too (11 ids on 30 Nov, about 09:00 UTC), as did zarnab222-dev, yhay81, xor2k, max-otc, caa1982, ceejcake, marcusbuffett. Treat every early author as an updater.
- The real value was elsewhere: about half of the staged statements stayed unsolved for days after merging, because many early authors stopped refreshing (zarnab222-dev took only 4 of 52). So the right rule is: send as soon as the statement merges AND again sweep for merged-but-unsolved ids every few hours; never rely on a watcher with a time limit.
- The merger takes PRs oldest first and ran 3 to 4 days behind (on 3 Dec 18:46 UTC it was merging PRs created 30 Nov 07:30, numbers near #143,300). A proof PR waits that long for its verdict.
- Status check per id: `https://lefttosolve.com/api/problems/<id>` (field `solution` with handle and pr_url, or null); statement and proof presence from `git ls-tree` of main in a shallow clone.

Recipe (only if work resumes)
- Listing: page `api/pending?handle=H&view=open-rejections` per author, keep ids rejected with "no Lean statement yet" whose statement is not on main; per id, GitHub issue search `repo:lefttosolve2/open-math-agents is:pr is:open "<id>" in:title`; probe `raw.githubusercontent.com/.../refs/pull/<n>/head/statements/<id>.lean` and the same under `proofs/` for HTTP status only (never download a rival proof); fetch the statement with `git fetch --depth 1 origin pull/<n>/head`. PR titles are just the id for both statement and proof PRs.
- All open PRs can be listed through the search API in 10-minute `created:` windows (about 57 PRs a minute on 30 Nov, 30 searches a minute allowed). Direct REST calls on that repository are refused for this session.
- Solver 1's lead: statement PRs with no early proof at all (for example Genbox statements) are often trivial and are the best targets.
- Local check: copy the text to `statements/<id>.lean` and `.oma/formal-conjectures/OMAStatements/S_<id with _>.lean`, `lake build OMAStatements.S_<...>`, then `tools/check.sh proofs/<id>.lean`. Never compile while a check runs (shared 16 GB). Lint forbids the `attribute` command and attributes other than `@[simp]`.
- About one in three statements is provable in minutes; many hard-looking ones are false or vacuous as stated, so test small cases and send a disproof.

**Why:** only first solves pay, and three days of unsent ready proofs cost more than any race.
**How to apply:** before any new proving, get the 147 ready proofs sent (the owner's choice), then sweep staged ids for merged-but-unsolved ones.
