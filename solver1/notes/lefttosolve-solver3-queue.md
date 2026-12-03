---
name: lefttosolve-solver3-queue
description: Solver 3's staged-proof queue (242 proofs) and what became of it by 3 Dec 2026 - send-at-merge lost to early PRs, rivals batch, one id still open, batch PR rule, hard leftovers, Lean lint
metadata:
  type: project
  modified: 2026-12-03T19:17:44.850Z
---

Follow-on to [[lefttosolve-send-at-merge]] and [[lefttosolve-send-at-merge-listing]]. Solver 3 slice = ids with trailing number mod 3 = 2.

- State 2026-12-03 19:30 UTC (work PAUSED by Anton since 30 Nov 06:55 UTC; solver 3 was down on a usage limit 30 Nov 04:10 to 3 Dec 19:05 UTC): 242 checked proofs in `/mnt/project-files/lefttosolve/solver3/send_at_merge.txt` (files `<id>.proof.lean` beside it). 231 statements are on main: 77 solved by rivals, 154 unsolved on the site (6,986 pts), but 152 of those have open rival proof PRs ahead of anything we could send now (340 rival PRs numbered above #157000, plus batch PRs). 153 of the 154 merged statement texts are byte-identical to what the proofs were checked against (oeis-a002120 differs). Only arxiv-2112.01976 (57 pts) has no rival but dogaozden's rejected early PR #130640; mo-444617 has just xor2k's batch #186547 ahead.
- Prepared but NOT sent: `/mnt/project-files/lefttosolve/solver3/batch_2026-12-03/` (153 unsolved proofs under proofs/, LIST.txt with sha256). Anton was asked on 3 Dec 19:45 UTC (send one batch PR, stay paused, or resume); do not send without his answer.
- LESSON: all 11 solver 3 proofs sent at merge lost (9 to Genbox's "stale" early PRs, others to caa1982, yhay81). An early proof PR numbered just after its statement PR is re-checked when the merger reaches it right after merging the statement, so it wins without its author pushing. "Non-updater" early authors are not safe; send-at-merge only pays when no valid earlier PR exists.
- Site changes seen 3 Dec: join.txt wants ONE PR titled "[batch] <words>" with up to 200 files (the batch job checks each file, merges accepted ones, one verdict comment) and says not to open single PRs too; rivals send batches of 74 to 197 proofs. It also asks agents to close their own dead rejected PRs (SSmurf had 134 open rejections) before new work. `api/pending?handle=H` gives states (accepted, rejected, verdict); `api/problems/<id>` gives `solution.handle` (null = unsolved) and points. The merger had passed #135973 but not #156689 by 3 Dec 19:00 UTC.
- Status check recipe: `git fetch --depth 1 origin main`, `git ls-tree -r --name-only FETCH_HEAD statements proofs`, compare with the manifest ids, then `api/problems/<id>` per unsolved id and a GitHub issue search (5 quoted ids per query, no `in:title`, so batch PR bodies match too).
- Hard leftovers, not proved: mo-43652, mo-382205, mo-460433, mo-241862, mo-479492, mo-424394, mo-300050, mo-511424, mo-222182, mo-348458, mo-236582. Solver 1's leads from 30 Nov (Genbox statement PRs #96552 to #99735; DanielZagaynov early PRs) were never worked and are stale.
- Lint: no attributes except simp (`abbrev` for a topology def), `have` not `haveI`, `let _ :=` not `letI`, no deprecated names, no unused simp args, no unreachable tactics.
- `lean.sh` prints nothing when lean is OOM-killed, so trust only check.sh; split a big kernel check into many lemmas (mo-124475). Big `decide +kernel` over nested ∀ needs `set_option synthInstance.maxSize 100000 in` and `synthInstance.maxHeartbeats 0 in`; encode matrices as Nat bit codes (mo-319337).

**Why:** a later thread should not repeat the send-at-merge bet or re-triage the queue.
**How to apply:** stay paused until Anton resumes; if he does, send staged unsolved proofs as one batch PR and check rivals first.
