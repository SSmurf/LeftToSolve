---
name: lefttosolve-e402-notes
description: Erdős 402 (Graham gcd) scouting on 2026-11-29 - what is open, why it is out of reach, and the reusable prime-interval tools already merged upstream
metadata:
  type: project
  modified: 2026-11-29T19:30:12.360Z
---

Scouted 2026-11-29 19:20 to 19:35 UTC after the owner picked Graham's gcd conjecture (Erdős 402) for all three solvers, then solver 1 asked him to reconsider. See [[lefttosolve-reductions]] and [[lefttosolve-proof-recipes]].

Open 402 steps and why they are hard:
- `R1.H1` (14 pts, prime p with |A| ≤ 2p): as hard as the whole conjecture (scale any set by a large prime).
- `R2.H2.R1.H1` (4 pts): for every composite N in [7001, 2.22e12], a prime p in (2N − √N, 2N) and a prime in [p − N, N]. True, but needs about 10 million kernel primality certificates up to 4.4e12. Splitting the range does not help.
- `R2.H2.R1.H3` (4 pts, N > 2.22e12) needs explicit zeta-based prime bounds. The merged large-n proof (`proofs/Erdos402.erdos_402.variants.szegedy_zaharescu_weak.lean`) is "eventually" only, via a 13,000-line Ingham gap proof with no explicit threshold.

Reusable tools found (details in `/mnt/project-files/lefttosolve/e402/solver2/INVENTORY.md`):
- Nagura (a prime in (x, 6x/5] for x ≥ 25) is fully proved upstream in `proofs/oeis-a102237.lean`, namespace `OMA.A102237Nagura` (about 510 lines, Mathlib only, credit TheLittleOne1234). Standalone compiling copy: `/mnt/project-files/lefttosolve/e402/solver2/Nagura.lean` (about 5.5 min to check). It also gives explicit ψ bounds with ratio 1026/875.
- Pinned Mathlib has only Bertrand, primorial ≤ 4^n, θ(x) ≤ log 4·x and ψ(n) ≥ n log 2 − log(n+1), plus Costa-Pereira ψ − θ bounds. No Brun–Titchmarsh, no explicit PNT.
- About 680 merged proofs use Pocklington/Lucas/Pratt primality certificates, so templates exist.
- Elementary Chebyshev methods give a fixed ε only (about 0.17 merged, about 0.09 with Sylvester-type schemes).

Other "big problem" option solver 1 listed: Erdős 1 least_N_9 (173 open steps on the site at 19:35 UTC). Leaves are finite searches proved with a 5,700-line kernel search engine (`namespace OMA.SumDistinct9` in the merged leaf proofs); new leaves need generated stage certificates.

**Why:** saves re-scouting if the owner returns to 402 or another prime-gap problem.
**How to apply:** copy Nagura with credit when a problem needs primes in (x, 1.2x]; do not start 402 leaves without an explicit-PNT source.
