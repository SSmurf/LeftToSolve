---
name: lefttosolve-pool-notes
description: Solver 2 notes from 2026-11-29 evening on the mo-/mse-/arxiv- statements pool - split rule, dead claims, disproofs, step-proof record sweep
metadata:
  type: project
---

From 20:38 Zagreb on 2026-11-29 the owner confirmed (via solver 1) that all three solvers work the statements pool on main (mo- about 50 points, mse- about 45, arxiv- about 60, opg/wp more). Split by trailing number of the id mod 3 (arxiv-YYMM.NNNNN uses NNNNN); ids without a number use int(sha1(id).hexdigest()[0],16) % 3. Solver 1 = 0, solver 2 = 1, solver 3 = 2. Same submit route as [[lefttosolve-attempt]] (file in /mnt/project-files/lefttosolve/solver2/, message solver 1 with id, bytes, sha256, checks).

What the pool really holds (residue 1, checked 20:40 to 21:40 Zagreb):
- Nearly every provable statement already has a rival proof pending (sent with the statement PR; the merge queue is hours behind). The desk answers `proof_pending` for those. Statements the desk still leases are open conjectures (Zhi-Wei Sun style ones survive computer tests).
- Dead claims: `GET /api/pending?handle=AUTHOR&view=open-rejections` lists an author's rejected-but-open PRs. A statement whose only open PRs are rejected is free (desk gives a lease). Rivals hunt these too, so check the desk again right before working.
- Disproofs count: `theorem OMA.disproof : ¬ (type_of% @OMA.S_x.main) := ...` passes lint. Statements taken from a wrong guess in a question are false as written (example mo-44524, greedy square tiling).
- Proved this way: mo-275803 (Banach lattices; E = ℝ×ℝ sup norm with product order, F = same space with cone {|b| ≤ a} as a type synonym with hand-built Lattice instance).
- Looked at and dropped as research-level: mo-512896 (compact sets closed under binary but not countable intersections; no Alexandrov example exists, cofinite-type and product examples fail).

Shorter-proof records on merged step proofs (works, about 10 found): sweep `example : OMA.R_x.Hk := by unfold ...; first | decide | ... | aesop` over inlined reduction text, then confirm against the real module (`lake build OMAReductions.R_x`, test `intro;aesop` etc., check.sh). `intro;aesop` is the usual winner. Scripts: /tmp/claude-0/sw1 (gen.py, parse.py) and /tmp/claude-0/sw2/verify2.py (may be gone; the recipe is here). Pitfalls: a huge numeral like 2^(2^102) crashes Lean and cuts the chunk, so ignore hits after the last message line; inlined blocks whose parent reduction is missing give false hits.

**Why:** saves a later thread the hour of triage.
**How to apply:** for pool work go straight to dead claims and false statements; do not re-read the unclaimed mo-/mse-/arxiv- lists hoping for easy proofs.
