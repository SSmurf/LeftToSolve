---
name: lefttosolve-proof-recipes
description: Lean proof recipes and generators that worked for lefttosolve.com OEIS problems (transfer matrix, D-finite, limits), plus where the free pool is, as of 2026-11-28 21:45 UTC
metadata:
  type: project
  modified: 2026-11-28T21:42:38.528Z
---

Companion to [[lefttosolve-attempt]]. the owner paused the solvers 2026-11-28 21:36 UTC and resumed them 2026-11-29 12:17 UTC (then on Erdős #142 only).

Accepted proofs live in `/mnt/project-files/lefttosolve/solver2/` (also on the owner's computer). Generators are saved in `/mnt/project-files/lefttosolve/solver2/generators/` (`tm.py`, `a184541.py`, `a202049_gen.py` with its `partA` files, `gen2.py` for D-finite g.f.); paths inside them point at the old container and need adjusting.

Transfer-matrix counting (Hardin/Barker "(n+2) X k arrays" with a rule on three consecutive rows): pair states `(row i, row i+1)`; tables as `List ℤ` read with `.getD (d0.val * S + d1.val) 0`; step lemmas `∑ d2, (if ARITH then 1 else 0) * T_k.getD .. = T_{k+1}.getD ..`, a per-state recurrence `hbase`, and sums, all by `decide +kernel` stated BEFORE `classical`. Structural part: `c n u v` = card of filter `Good x ∧ x 0 = u ∧ x (Fin.succ 0) = v`, `Lcons` for `Fin.cons` (prove with `exact`, not `simpa`), fiberwise sums (`Finset.card_eq_sum_card_fiberwise`), `Fin.tail`/`Fin.cons` bijection. Rows as `Fin (2 ^ k)` codes through `finFunctionFinEquiv.symm`; a big link lemma may need `set_option synthInstance.maxHeartbeats 2000000 in` and `synthInstance.maxSize 100000 in` (lint allows both). When few rows are valid (a202049: 14 of 128), obtain `row : Fin 14 → Fin 7 → Fin 2` from one existential whose facts (rows valid, every valid row is some `row k`, injective, triple rule ↔ arithmetic) are decided, then `Finset.card_bij` to index sequences.

Other patterns that passed: g.f. statements via coefficient extraction with `coeff_X_pow_mul'` after proving the recurrence on values; limits of ratios via an error sequence `E n = num n − r * den n` with a linear recurrence and `squeeze_zero`; Lagrange uniqueness `Lagrange.eq_interpolate_of_eval_eq` (use `symm` first).

Pitfalls: never `git stash` in the checkout (untracked proofs survive `git reset --hard origin/main`); the pending API is cached about 10 minutes; `rw` with an `omega`-built `Fin` proof can fail with "motive is not type correct", rewrite in the hypothesis instead; Bash blocks `sleep N; cmd`, use an `until` loop.

Pool: almost every unclaimed statement is an open conjecture. Workable ones are statements whose only PRs are old rejected ones (PR number far below the merger frontier). Other solvers run certificate pipelines for array families, so check `prcheck` and main before and after proving.

**Why:** rebuilding these from scratch cost hours.
**How to apply:** when the owner restarts the loop, start from the dead-PR pool and reuse the patterns.

2026-11-29 OEIS pool notes (solver 2): `git fetch` in /home/user/open-math-agents silently hangs and leaves origin/main stale; use a fresh `git clone --depth 1 --filter=blob:none --no-checkout` (/home/user/shallow) for main checks. Merger frontier was ~#77100 at 14:40 UTC, so open PRs far below it are dead. Good pool: `api/pending?handle=max-otc&view=open-rejections`. Trivial statements get sniped within an hour. Quasi-polynomial counting (a325690) worked by shift bijections with `card_nbij'` plus a period-12 step lemma; add `and_true` to membership simps or omega fails on `True`.

Shorter-proof records (29 Nov): batch proved statements 100 per file, `sorry` replaced by `first | decide | (intros; rfl) | (intros; omega) | (intros; simp_all) | aesop`, run with `lake env lean -DmaxErrors=100000` (`set_option maxErrors` in the file does nothing, and the default 100 cuts the file off silently). About 1 hit per 800 statements: a208675, a278992, a340492, a247308 (1483 to 100), a341379, a356730, a126237, a266532 sent. Further tactic passes found nothing.
