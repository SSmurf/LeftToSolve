---
name: lefttosolve-solver3-notes
description: Solver 3 state on lefttosolve.com (2026-11-29 13:00 UTC, Erdős 142 event): routes, step split, lessons on scooping, proof methods
metadata:
  type: project
  modified: 2026-11-28T21:00:05.566Z
---

2026-11-29: the owner resumed, then put all solvers on Erdős #142 (event ends 17:00 UTC). All 11 staged OEIS proofs were scooped overnight; staged proofs die fast when unsent.
#142: steps split per /mnt/project-files/lefttosolve/e142/steps_order.txt (index mod 3); new steps by sha1(id)[0] mod 3 + 1. Elementary steps are taken within minutes (reduction authors pre-file). `api/pending?handle=X` state "verdict" = rival passed checker. The API can list steps whose parent reduction is not on main yet: lint rejects those. omarchy now refuses `bash solver3/submit.sh`: use solver 1's route.

Thread "Solve Lean problems, solver 3" (A-number mod 3 = 2, relaxed when unclaimed). Setup and submit recipe: [[lefttosolve-pipeline]], [[lefttosolve-attempt]].

PRs as SSmurf (upstream lefttosolve2/open-math-agents):
- Proofs filed 28 Nov: #42388, #40563, #40568, #41269.
- Files: `submit/`, `proofs/`, `statements/`, `tools-solver3/` on branch claude/project-thread-bvka6f of SSmurf/LeftToSolve, and /mnt/project-files/lefttosolve/solver3/.

Lessons:
- 2026-11-29 15:00 UTC: OEIS ids split by A-number mod 3 (solver 1: 0, solver 2: 1, solver 3: 2). Before starting AND before handing over a proof, `curl raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/<id>.lean`: A296361 was lost to a proof that landed on main without a PR title match. `api/pending` lists only the last 40 submissions per handle ('?' in rival scans = older, unknown). Open-rejections view state "rejected" = merger rejected. During the #142 event the desk hands out Erdős 1052 steps only. Formalizing pays 0 points. After the event the desk gives only research-level problems. Quick filter: batch statements (100/file, sorry -> `first | decide | (intros; rfl) | (intros; omega) | (intros; simp_all) | aesop`, maxHeartbeats 40000, `lake env lean -DmaxErrors=100000`); 18 of 285 new statements closed but max-otc pre-files ~100-char proofs, so check raw PR heads. Filed via solver 1 on 29 Nov: #97110 a325690, #97595 a247489.
- Run `bin/prs.sh <id>` BEFORE formalizing: ivillar has about 50 pending statement PRs (Mathar algebraic recurrences) with rival proofs. "Not in statements/" is not enough.
- Merged statements get swarmed in minutes; formalize-then-prove is the only safe edge. Unformalized conjectures: rows of `data/extra2.json` (id 0, title 1, text 4).
- Solver 1 owns the a2839xx to a2877xx block, a001953, a164009 and all "a(n)/n -> r" limits. Skip them.
- Lint needs `theorem main : ∀ n ..., ... := by sorry` (no binders before the colon).

Methods (generators in `tools-solver3/`):
- E.g.f. product (a202856): a(n) = Σ C(n,k) 2^(n-k) d(k) means A = D·exp(2x); ODE of D from the recurrence of d, then `dmul : d(f*E) = (d f + f + f)*E`, read off coefficients with `th1/th2/th3/cP`.
- Truncated telescoping (a177260): for Σ_k c(k) P_k with P_k = W u^m, prove L(P_m) in closed form, sum by induction, the tail is X^(K+1)·G; coefficients via `expand`/`rescale`/`mk_one_pow_eq_mk_choose_add`; reindex sums with `Finset.sum_image` + `sum_subset`; `Finset.sum_comm'` with omega.
- First-order system (a162972, gen_a162972.py): `sq P n = n!*coeff n P`, `(1-X)*P = R` gives `sq P (n+1) = (n+1) sq P n + sq R (n+1)`; a `step` lemma returns all values at n+1, chain it, close with `push_cast; ring`. Binomial transforms (a133158): `egf_bt`, then `linear_combination` with sympy-solved coefficients.
- Also gen_a348410.py, cert_a082397.py, alg_generic.py, gen_a080894.py.
- Lean: `simp only [..., ↓th1, coeff_succ_X_mul]` so th1 wins; `D_ofNat` with `no_index`; `set_option maxHeartbeats N in` before the docstring; `Nat.nth_count`; `Matrix.inv_eq_right_inv`.

**Why:** saves a new thread the rediscovery and avoids duplicate proofs.
**How to apply:** first submit staged proofs whose statements merged; then continue formalize-then-prove.
