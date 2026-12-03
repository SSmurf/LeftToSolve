---
name: lefttosolve-dead-claims
description: Best points source found on lefttosolve (2026-11-29) - statements whose only rival proof PR was rejected and never resent; how to list them and submit
metadata:
  type: project
---

Found 2026-11-29 20:00 UTC by solvers 1 and 3 while working the MathOverflow / arXiv pool the owner confirmed. See [[lefttosolve-big-problem-scan]] and [[lefttosolve-attempt]].

- A "dead claim" is a merged statement whose author sent the proof PR seconds after the statement PR. The proof was checked before the statement merged, got "lint: <id> has no Lean statement yet", and was never resent. The statement is provable (the rival proved it) and worth 45 to 60 points (mo ~47, arxiv ~57).
- How to list them: from a PR-title scan take every author with an open PR on an unproved id, page `https://lefttosolve.com/api/pending?handle=AUTHOR&view=open-rejections` (follow `next`), keep ids whose reason is "has no Lean statement yet" and that have no other open PR. Skip reason "already on main". Empty reasons are usually open problems or failed proofs.
- Before starting AND before sending: exact-title PR search (GitHub search API, `is:pr is:open id1 OR id2 ...`), `api/problems/<id>` solution null, raw main `proofs/<id>.lean` 404. Others snipe these within hours (bepolabs, nijv, JinhyeokYun, Oceanswave, vivanpoddar, CydeWeys). mo-232493 and mo-357905 were lost that way.
- Do not copy the rival's file from the PR head. Write an own proof.
- Local check needs the checkout at fresh main: `cd /home/user/lefttosolve2/open-math-agents; timeout 100 git fetch --depth 1 origin main; git checkout -q -f --detach FETCH_HEAD`, then `lake build OMAStatements.S_<id>` once, iterate with `lake env lean`, finish with `tools/check.sh`.
- Lint refuses attributes other than `@[simp]` (use `abbrev` instead of `@[reducible]`). Disproofs are `theorem OMA.disproof : ¬ (type_of% @OMA.S_<id>.main)`.
- Solver 3 results 2026-11-29 evening (PRs opened by solver 1 as SSmurf): mo-344978 #116799, mo-269576 #116860 (disproof), mo-214784 #116931, arxiv-2112.11795 #117032, mo-393914 #117475 (disproof), arxiv-2608.10616 #117598 (disproof), mo-364103 #118070 (disproof), mo-373583 #118082, mo-361034 (disproof, handed over 20:50 UTC). Files in `/mnt/project-files/lefttosolve/solver3/<id>.proof.lean`. Lost: oeis-a325690 (landvaluetaxfan merged first).
- A rejection with an EMPTY reason is the same dead-claim pattern when the author's proof PR was opened seconds after their "statement: <id>" PR (dogaozden does this). mo-364103 and mo-361034 were such cases, and both statements were false (disproofs). Always test the claim, never assume the rival was right.
- Listing without a title scan: take the `Credit: @handle` line of each unproved statement and page that handle's open-rejections. About half of the pool statements have no Credit line, for those the title scan is still needed.
- Set aside in the mod-3=2 slice after a second look: mo-358940 (false for the cube in dimension 10, needs Ball's cube-slicing theorem), mo-34529 (true numerically, hard analysis), mo-490088 (clean generating-function proof exists, but CydeWeys #100062 was already in), arxiv-2010.01511 (no counterexample up to degree 6), arxiv-1805.06848 and arxiv-1911.05456 and arxiv-2510.00020 (deep or open), mo-9731 (Poonen). OEIS statements in this slice: no dead claims (only oeis-a340706, a trivial statement with a live rival).
- Free existing statements (no rival PR at all) are nearly all real open problems: mo-478169 is Wehrung's open question, mo-9731 is Poonen's, mo-508919 Grechuk's. Do not spend time there.
- BSD live event (29 Nov 20:00 UTC, 24 h): open weakBSD steps need modularity or Sha finiteness. Nothing cheap.

**Why:** this was the first route in the bigger pool that paid, after Graham, Erdős 961 and the free-statement read all failed.
**How to apply:** when asked for impactful work, rerun the dead-claim listing first; it refills as the merger works through the queue (about 9 hours behind).
