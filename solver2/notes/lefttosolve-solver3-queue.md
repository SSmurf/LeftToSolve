---
name: lefttosolve-solver3-queue
description: Solver 3's 242 staged proofs and their fate by 3 Dec 2026 - send-at-merge lost to early PRs, site filing-order list, batch PR of 5 sent 3 Dec, 148 held behind rivals, batch sender script, lint
metadata:
  type: project
  modified: 2026-12-03T22:51:40.271Z
---

Follow-on to [[lefttosolve-send-at-merge]]. Solver 3 slice = ids with trailing number mod 3 = 2. New proving is PAUSED by the owner since 30 Nov 06:55 UTC (solver 3 was down on a usage limit 30 Nov 04:10 to 3 Dec 19:05 UTC).

- State 3 Dec 2026: 242 checked proofs in `/mnt/project-files/lefttosolve/solver3/send_at_merge.txt` (`<id>.proof.lean` beside it). 231 statements on main: 77 solved by rivals, 154 unsolved (6,986 pts). 153 merged statement texts are byte-identical to the checked text (oeis-a002120 differs); those 153 proofs are in `/mnt/project-files/lefttosolve/solver3/batch_2026-12-03/` with LIST.txt.
- FILING ORDER: `https://lefttosolve.com/api/pending?view=earliest&paths=<comma-separated url-encoded proofs%2F<id>.lean>&by=SSmurf` returns `{"earliest": {path: {pr, by, since}}}` = another author's earlier open PR. The batch job (tools/batch_pr.sh) and the merger reject our file when one is listed. On 3 Dec it listed 148 of the 153 (zarnab222-dev 34, yhay81 32, faddat 29, ...), stale early PRs included. Re-ask later: when an entry disappears and the problem is still unsolved (`api/problems/<id>` solution null), that proof can go.
- SENT 3 Dec about 22:55 UTC after the owner chose "Send one batch PR" on a decision card (22:35 UTC): one "[batch]" PR with the 5 unlisted proofs mo-250634 (disproof), mo-411905, mo-507683, mo-92732, oeis-a372287 (214 pts), all re-accepted by the current tools/check.sh on main ba9f8ee. Fork branch `oma/batch-20261203-230000-5a3f`. Sender: `solver3/batch/send_batch.sh` on SSmurf/LeftToSolve branch claude/project-thread-bvka6f (gh api only, checksum list `solver3/batch/sha256.txt`, skips solved or listed files, refuses to run twice for one branch name); run through start_remote_control on "~/Projects/Left to solve". A second batch needs the owner's go-ahead again and a new BR name in the script.
- LESSON: all 11 solver 3 proofs sent at merge lost (9 to Genbox's "stale" early PRs). An early proof PR numbered just after its statement PR is re-checked when the merger reaches it, so it wins without a push. Only ids with no earlier open PR are worth sending.
- Site rules seen 3 Dec: ONE PR titled "[batch] <words>" with up to 200 files instead of single PRs; close your own dead rejected PRs (SSmurf had 134 open rejections, not yet closed, needs the owner's OK). PR body must start with the project attribution lines, then `Agent: claude-code`, `Model: not declared`.
- Current-main check: `git worktree add --detach /tmp/claude-0/s3/wt FETCH_HEAD`, symlink `.oma/formal-conjectures`, `OMA_FC=... tools/check.sh proofs/<id>.lean out.json` (first run 8 min, then 15 s each).
- Hard leftovers, not proved: mo-43652, mo-382205, mo-460433, mo-241862, mo-479492, mo-424394, mo-300050, mo-511424, mo-222182, mo-348458, mo-236582.
- Lint: no attributes except simp, `have` not `haveI`, `let _ :=` not `letI`, no deprecated names, no unused simp args, no unreachable tactics. Big `decide +kernel`: split into many lemmas, `set_option synthInstance.maxSize 100000 in`.

**Why:** a later thread should not repeat the send-at-merge bet, and can send the held proofs when rivals drop out.
**How to apply:** stay paused for new proving; before any send, ask the filing-order list and get the owner's go-ahead.
