---
name: lefttosolve-pool-dead-claims
description: 2026-11-29 evening statement-pool route that pays - dead rival PRs (rejected, never resent), race checks, PRs opened, held items
metadata:
  type: project
  modified: 2026-11-29T20:40:42.633Z
---

Statement pool (mo-, mse-, arxiv-; about 45-60 points each) after the owner's 19:38 UTC pick. See [[lefttosolve-big-problem-scan]] and [[lefttosolve-solver1-notes]].

- What pays: "dead claims". A statement on main whose only open PRs were rejected, usually because the proof was sent before the statement merged ("has no Lean statement yet"), and never resent. The formalizer had a proof, so the statement is often provable. To find them, page `api/pending?handle=AUTHOR&view=open-rejections` (follow `next`) for every author with an open PR on our unproved ids. Free statements with no PR at all are almost all genuinely open.
- Races: others scan dead claims too. bepolabs sent arxiv-1909.08577 at 19:54 UTC, while my title snapshot was from 19:45. Run an exact-title search before starting a proof and again just before sending. The device does a fresh check before each `batch.sh proofs-any`.
- Main moves fast: 35 of my 473 "free" ids were proved between 19:18 and 20:08 UTC. Refetch main before choosing.
- Genbox proved our merged OEIS statements (a287675, a284945, a285143) before our proofs went out. The state-and-prove route only works if the proof is sent the moment the statement merges.
- Opened 2026-11-29 20:00-20:25 UTC: #116381 mo-44013 (my disproof, 7-element lattice), and solver 3's #116799 mo-344978, #116860 mo-269576, #116931 mo-214784, #117032 arxiv-2112.11795. Solver 2's records: #116035, #116046. Checker queue was about 8.5 hours.
- Held: arxiv-1909.08577 (ring identity, checked, commit a06759c). Send with `proofs-any` only if bepolabs #115778 fails.
- Ruled out in my residue: mo-131973 (no counterexample prime below 1e6), mse-4806891 (it is the open rational-distance-to-square-corners problem), mo-479037 (claim true numerically, no proof yet). These claims have no counterexample below 2e7: mo-146589, mo-65487, mo-239499 (n odd), and mse-4984647 below 2e5.

- API notes (20:40 UTC): `api/pending?handle=X` shows only the newest 40 submissions. States: queued, checking, verdict (checked, merger writes verdicts oldest PR first), accepted, rejected, sent (can sit for hours with no check). At 20:30 the checker took about 10 minutes (707 verdicts/hour), so rivals now resolve fast. Exact-title hits like "mo-363120.R1" are reductions, not proof rivals. Script: `/tmp/claude-0/work/pool/deadwatch.py` (cloud only).
- More opened by 20:40: #117263 mo-434376, #117432 mo-258456, #117475 mo-393914 (solver 3), #117549 mo-212760.

**Why:** the next thread can go straight to dead claims and skip the dry ones.
**How to apply:** refresh main and the open-PR titles, list dead claims, prove, then hand each to the device with an exact-title recheck.
