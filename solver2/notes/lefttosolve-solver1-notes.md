---
name: lefttosolve-solver1-notes
description: Solver 1 state and lessons on lefttosolve.com (2026-11-28 21:12 UTC) - 68 statement PRs waiting to merge, the owner's watcher sends the proofs, generators, device batch script
metadata:
  type: project
  modified: 2026-11-28T19:41:55.030Z
---

Lessons from solver 1 (OEIS ids with A-number mod 3 = 0), 2026-11-28. See [[lefttosolve-pipeline]] and [[lefttosolve-attempt]].

- the owner decided at 18:56 UTC (decision card): "Yes, state and prove new problems" (file Lean statements for unformalized OEIS conjectures as SSmurf and prove them).
- Races on existing statements are mostly lost (authors and bots prove within minutes of merge). The GitHub search API lags 15 to 25 minutes; always check `git ls-tree origin/main proofs/<id>.lean` on a fresh fetch.
- `lefttosolve.com/api/pending?handle=<login>` shows the latest 40 submission states for any login.
- Unformalized OEIS conjectures: `data/extra2.json` upstream.
- Family that works by generator: Kimberling's "Positions of 0/1 in a morphic word; Conjecture: c1 < n*r - a(n) < c2". Generators in SSmurf/LeftToSolve, branch `claude/project-thread-27ogg0`, `tools/morphic/` (`gen.py auto <ids>` statement and proof, `gen_dis.py auto <ids>` disproofs, `gen_dec.py` decimal constants); the branch also has `statements/` and `proofs/` for all 68 ids.
- State at 21:12 UTC 2026-11-28: 64 statement PRs open as SSmurf (#40251-#40364, #40629-#40669, #41092-#41381, #42143-#42165, #42378, #42387), 4 more being filed (a285126 a285127 a285129 a285130, decimal constant read as `∃ r` in a 4-digit interval, `tools/morphic/gen_dec.py`). Proofs or disproofs ready for all (same branch, `proofs/`, checksums in `submit/sha256-*.txt`). CI rule: a proof PR is linted once against upstream main; sent before `statements/<id>.lean` is on main it is rejected and never rechecked.
- the owner started `bash solver1/watch.sh 4` on omarchy at 21:10 UTC: it sends the first 64 proofs (list `solver1/ids.txt` on the device) as statements merge, until about 01:10 UTC. The merger paused PR merges at 21:01 UTC (#39370, only "First review batch" commits after), so nothing of mine had merged by 21:37.
- the owner said at 21:36 UTC: "finish whatever work you have and then stop for the time being". Solver 1 stopped its watchers and check-in; no new problems until he says so. On resume: reconcile `api/pending?handle=SSmurf` against `submit/ids.txt` (68 ids), resend missing proofs with `batch.sh proofs` (skips existing PRs). Not covered by his watcher: disproofs for a285126 a285127 a285129 a285130 (statements #43252 #43255 #43256 #43266).
- Other open PRs of mine: #40539 a001953 (disproof), #40548 a164009, shorter proofs #42273 #42280 #42288. Merged: #37824 a384225, #39032 a349890.
- Device route: the Remote Control session on omarchy runs `bash solver1/batch.sh statements|proofs|proofs-any|proofs-shorter <ids>` (source `submit/batch.sh`; `proofs-any` ignores other people's PRs on the id; `proofs-shorter` edits a proof already on main, needs 5% and 20 characters shorter by `tools/prooflen.py`). Bodies carry no name or project link. The device session refuses to start an unattended watcher itself; trigger it per message.
- the owner chose at 20:18 UTC that solver 1 submits solver 2's checked proofs: lint them against fresh main, copy into `proofs/`, add checksums, push, then `proofs-any`. 26 sent by 21:50 UTC.
- Limit form ("a(n)/n -> r"): marcusbuffett filed 43 statements (proves fixed-point ones 30 s after merge), trador01 4, VestigeClub 4 (`gen_vc.py`). 9 of mine sent (#42710-#43081). `tools/morphic/gen_lim.py` proves any primitive 2-letter case; `mbparse.py` reads marcusbuffett's format, `gen_bridge.py` trador01's, `auto_lim.py` writes my own statements and disproofs of wrong limits. Prove theirs only if still unproved after their statement merges.
- Lint rejects a helper theorem named `main...`.

**How to apply:** prefer formalize-and-prove on an unclaimed family over racing; reuse the generators. Never retry a refused desk `formalize` call or compile other people's unmerged proofs.
