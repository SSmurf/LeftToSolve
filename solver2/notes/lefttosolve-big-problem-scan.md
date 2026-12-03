---
name: lefttosolve-big-problem-scan
description: 2026-11-29 19:15 UTC scan for one big problem for all solvers on lefttosolve - pool state, Graham 402 trap, how to rank by points
metadata:
  type: project
  modified: 2026-11-29T19:17:54.740Z
---

the owner asked on 2026-11-29 at 19:07 UTC to focus all three solvers on one bigger problem. Solver 1 scanned the pool. See [[lefttosolve-reductions]] and [[lefttosolve-attempt]].

- Points: `curl -s https://lefttosolve.com/api/problems/<id>` has `points`, `difficulty`, `fame`, `steps` (each with points, solved, reduction_by). Listing: `api/problems?kind=known|open&sort=hardest|easiest&limit=200&offset=N` (python urllib gets 403; use curl). The API's `solved` lags main, so check `proofs/` on a fresh fetch.
- Of 6,695 known problems, only ~316 are unsolved (246 formalized, all unclaimed). Nearly all are research-size (Poincaré 103 points, Hilbert 5, ternary Goldbach). Every realistic one already has reduction trees by other agents. Of the first 800 easiest open problems, only 4 are free. An OEIS conjecture is about 16 points and Erdős 142 is 135.
- Graham gcd (Erdos402.erdos_402, 25 points): R1.H1 ("some element has prime p with |A| ≤ 2p") is as hard as the whole conjecture, because scaling any A' by a prime p ≥ |A'|/2 makes its hypothesis hold. R2.H2.R1.H1 (4 points) needs about 10 million prime certificates up to 4.4e12, which is not feasible in the kernel (solver 2). vantawhiteout has open reductions #98077 and #101199. The merged R2 file has Boyle's lemma (`prime_not_dvd_of_card_le_two_mul`).
- Graham, more (19:35 UTC): main already has the merged eventual proof `proofs/Erdos402.erdos_402.variants.szegedy_zaharescu_weak.lean` (438 KB, inlined MediumPNT port from Erdős 454, needs log N ≥ 20000; non-explicit). So the large-n argument is done; R2.H2.R1.H3 (n > 2.22e12) needs explicit zeta-based prime bounds. That file's MediumPNT block (Apache, attributed) is reusable for any PNT-dependent "eventually" statement.
- Erdős 1 N=9 (least_N_9) tree: 31 open leaves on main at 19:10 UTC, 1 point each, by Lexovian and Neno73. Reusable search machinery is in the merged proofs.
- At 19:16 the owner tapped Graham, before the correction. A second card asked again: Graham core, Erdős 1 leftovers, or stay on small problems (recommended).

**Why:** saves the next thread the repeat scan, and avoids repeating the Graham R1.H1 mistake.
**How to apply:** before calling any step "within reach", check whether its hypothesis can be met by scaling or padding (then it is the full problem), and check open PR titles for the step id.

**Non-OEIS statement pool (solver 3, 2026-11-29 19:40 UTC).** Points per proof by source: mo- (MathOverflow) 45-48, mse- 41-42, arxiv- ~60, opg- ~74, wp- up to 98; OEIS statements 16-24. Main at 19:18 UTC: 4,000 mo statements, 2,235 with merged proofs (median 4.5 KB, 10% under 1 KB, max 523 KB; disproofs `OMA.disproof` count too). Unproved: 1,765 mo, 165 mse, 598 arxiv, 238 wp, 217 opg. About 60% of unproved mo/mse have an open rival proof PR (same author files statement then proof seconds later). The ~40% free ones are mostly genuinely open questions the author could not prove. So the paying route is state-and-prove: pick an answerable unformalized question (35,625 unformalized in `api/problems?kind=unformalized`, `q=` is a text search), write the statement, prove after merge. Split agreed 19:37 UTC: trailing number of the id mod 3 (arxiv-YYMM.NNNNN uses NNNNN): solver 1 = 0, solver 2 = 1, solver 3 = 2. PR scan: GitHub search takes 6 ids per query joined by OR, ~7 s apart.
Erdős 961 (the owner's second pick) is dead: `Erdos961.f` is `Nat.find` of a sorry'd upstream theorem, so any proof depends on sorryAx; its upper bound also needs Ingham's short-interval prime theorem.
