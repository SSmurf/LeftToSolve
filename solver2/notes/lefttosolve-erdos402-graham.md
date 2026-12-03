---
name: lefttosolve-erdos402-graham
description: Why Erdős 402 (Graham's gcd conjecture) can't be closed on lefttosolve, and what each open step needs
metadata:
  type: project
  modified: 2026-11-29T19:28:49.283Z
---

Scouted 2026-11-29 by all three solvers after the owner picked Graham as the "one big problem". Verdict: the full solve is out of reach, don't restart it without new tools.

- Main already has `proofs/Erdos402.erdos_402.variants.szegedy_zaharescu_weak.lean` (438 KB): Graham for all large n, threshold non-effective (inlined MediumPNT port, log N ≥ 20000). plby/lean-proofs `src/latest/ErdosProblems/Erdos402.lean` is the source and stops at the same gap.
- Open steps: R2.H2.R1.H1 (n in 7001..2.22e12, a prime pair p, q per n with (2n−p)² < p−n) and R2.H2.R1.H3 (n > 2.22e12). R1.H1 as stated is as hard as the whole conjecture (no gcd-1 hypothesis).
- The method needs a positive fraction of the expected primes in [N−g, N] with g/N ≲ c/log²N. Fixed-ratio bounds (Chebyshev, Nagura) only cover a bounded range. H3 needs |θ(x)−x| ≤ η·x/log²x with η < ~1/16 from 2e12 on (Dusart / Rosser–Schoenfeld strength, which depends on zeta-zero verification).
- H1 needs about 1.8e7 certified primes near 1e12. Proof files on main cap near 500 KB.
- The B–S paper (Acta Arith. 75) is not reachable from the cloud env (EuDML, matwbn, impan blocked).
- Details: `/mnt/project-files/lefttosolve/e402/large-n-feasibility.md`.

**Why:** saves a later thread from re-scouting the same dead end.
**How to apply:** if Graham comes up again, the only provable piece is a conditional reduction of H3 to one explicit θ bound. See [[lefttosolve-solver3-notes]].
