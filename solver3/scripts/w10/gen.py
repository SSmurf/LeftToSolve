import sys
ID="oeis-a162972"
stmt = r'''import Mathlib

/-!
# OEIS A162972, conjectured recurrence (R. J. Mathar, Jul 26 2022)

A162972: "Number of cycles in all non-derangement permutations of {1,2,...,n}."
The sequence starts `1, 2, 9, 38, 210, 1339, 9870, 82368, ...` (offset 1).

The OEIS entry gives the exponential generating function

  `E.g.f.: (z*exp(-z) + (exp(-z)-1)*log(1-z)) / (1-z)`

and the conjecture

  `a(n) + (-3*n+8)*a(n-1) + (n-3)*(3*n-14)*a(n-2) + (-n^3+19*n^2-98*n+156)*a(n-3)`
  `+ (-4*n^3+56*n^2-258*n+395)*a(n-4) + (-6*n^3+84*n^2-395*n+624)*a(n-5)`
  `- (n-5)*(4*n^2-41*n+106)*a(n-6) - (n-5)*(n-6)^2*a(n-7) = 0`.

Here `a(n)` is `n!` times the coefficient of `z^n` in the e.g.f., written with formal power
series over `ℚ`. The recurrence is stated for `n ≥ 8`, where all indices are at least the
offset `1`.
-/

namespace OMA.S_oeis_a162972

open PowerSeries

/-- `exp(-z) = Σ_{n ≥ 0} (-1)^n z^n / n!`. -/
noncomputable def expNeg : PowerSeries ℚ := mk fun n => (-1 : ℚ) ^ n / (n.factorial : ℚ)

/-- `log(1-z) = -Σ_{n ≥ 1} z^n / n`. -/
noncomputable def logOneSub : PowerSeries ℚ := mk fun n => if n = 0 then 0 else -1 / (n : ℚ)

/-- `1/(1-z) = Σ_{n ≥ 0} z^n`. -/
noncomputable def geom : PowerSeries ℚ := mk fun _ => (1 : ℚ)

/-- The e.g.f. `(z*exp(-z) + (exp(-z)-1)*log(1-z)) / (1-z)` of A162972. -/
noncomputable def egf : PowerSeries ℚ := (X * expNeg + (expNeg - 1) * logOneSub) * geom

/-- A162972: `a(n) = n! [z^n] egf`. -/
noncomputable def a (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n egf

/-- Mathar's conjectured recurrence for A162972. -/
theorem main : ∀ n : ℕ, 8 ≤ n →
    a n + (-3 * (n : ℚ) + 8) * a (n - 1) + ((n : ℚ) - 3) * (3 * (n : ℚ) - 14) * a (n - 2)
      + (-(n : ℚ) ^ 3 + 19 * (n : ℚ) ^ 2 - 98 * (n : ℚ) + 156) * a (n - 3)
      + (-4 * (n : ℚ) ^ 3 + 56 * (n : ℚ) ^ 2 - 258 * (n : ℚ) + 395) * a (n - 4)
      + (-6 * (n : ℚ) ^ 3 + 84 * (n : ℚ) ^ 2 - 395 * (n : ℚ) + 624) * a (n - 5)
      - ((n : ℚ) - 5) * (4 * (n : ℚ) ^ 2 - 41 * (n : ℚ) + 106) * a (n - 6)
      - ((n : ℚ) - 5) * ((n : ℚ) - 6) ^ 2 * a (n - 7) = 0 := by
  sorry

end OMA.S_oeis_a162972
'''
head = r'''import OMAStatements.S_oeis_a162972
import Mathlib

/-!
# Mathar's recurrence for A162972

Write `E = exp(-z)`, `L = log(1-z)`, `Q = 1/(1-z)` and `sq P n = n! [z^n] P`.  Since
`(1-z) Q = 1`, the e.g.f. is `E Q - E + E L Q - L Q` (`a_eq`).  The six sequences
`sq (E Q)`, `sq (E L)`, `sq (E L Q)`, `sq (L Q)`, `sq E = (-1)^n` and `n!` satisfy first order
recurrences in `n`: those of `E Q`, `E L Q`, `L Q` come from multiplying by `1 - z` (`shift`),
the one of `E L` from `(E L)' = -E L - E Q` (`shiftU`).  Expressing `a(m+1), ..., a(m+8)` through
the six values at `m`, the recurrence becomes a polynomial identity.
-/

namespace A162972Proof

open PowerSeries OMA.S_oeis_a162972

/-- `n! [z^n] P`. -/
noncomputable def sq (P : PowerSeries ℚ) (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n P

theorem shift (P R : PowerSeries ℚ) (h : (1 - X) * P = R) (n : ℕ) :
    sq P (n + 1) = ((n : ℚ) + 1) * sq P n + sq R (n + 1) := by
  unfold sq
  rw [← h, sub_mul, one_mul, map_sub, coeff_succ_X_mul, Nat.factorial_succ]
  push_cast
  ring

theorem hQ : (1 - X) * geom = 1 := by
  rw [mul_comm]
  exact mk_one_mul_one_sub_eq_one ℚ

theorem dE : d⁄dX ℚ expNeg = -expNeg := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [expNeg, coeff_mk, Nat.factorial_succ]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem dL : d⁄dX ℚ logOneSub = -geom := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [logOneSub, geom, coeff_mk]
  rw [if_neg (Nat.succ_ne_zero n)]
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem sqE (n : ℕ) : sq expNeg n = (-1 : ℚ) ^ n := by
  unfold sq expNeg
  rw [coeff_mk]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem sqE_succ (n : ℕ) : sq expNeg (n + 1) = -sq expNeg n := by
  rw [sqE, sqE, pow_succ]
  ring

theorem sqL (n : ℕ) : sq logOneSub (n + 1) = -(n.factorial : ℚ) := by
  unfold sq logOneSub
  rw [coeff_mk, if_neg (Nat.succ_ne_zero n), Nat.factorial_succ]
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem shiftD (n : ℕ) :
    sq (expNeg * geom) (n + 1) = ((n : ℚ) + 1) * sq (expNeg * geom) n - sq expNeg n := by
  rw [shift (expNeg * geom) expNeg (by linear_combination expNeg * hQ) n, sqE_succ]
  ring

theorem shiftU (n : ℕ) :
    sq (expNeg * logOneSub) (n + 1) =
      -sq (expNeg * logOneSub) n - sq (expNeg * geom) n := by
  have h : d⁄dX ℚ (expNeg * logOneSub) = -(expNeg * logOneSub) - expNeg * geom := by
    rw [Derivation.leibniz, dE, dL]
    simp only [smul_eq_mul]
    ring
  have hc := congrArg (coeff n) h
  rw [coeff_derivative, map_sub, map_neg] at hc
  unfold sq
  rw [Nat.factorial_succ]
  push_cast
  linear_combination (n.factorial : ℚ) * hc

theorem shiftG (n : ℕ) :
    sq (expNeg * logOneSub * geom) (n + 1) =
      ((n : ℚ) + 1) * sq (expNeg * logOneSub * geom) n
        - sq (expNeg * logOneSub) n - sq (expNeg * geom) n := by
  rw [shift (expNeg * logOneSub * geom) (expNeg * logOneSub)
    (by linear_combination (expNeg * logOneSub) * hQ) n, shiftU]
  ring

theorem shiftH (n : ℕ) :
    sq (logOneSub * geom) (n + 1) =
      ((n : ℚ) + 1) * sq (logOneSub * geom) n - (n.factorial : ℚ) := by
  rw [shift (logOneSub * geom) logOneSub (by linear_combination logOneSub * hQ) n, sqL]
  ring

theorem a_eq (n : ℕ) :
    a n = sq (expNeg * geom) n - sq expNeg n + sq (expNeg * logOneSub * geom) n
      - sq (logOneSub * geom) n := by
  have h : egf = expNeg * geom - expNeg + expNeg * logOneSub * geom - logOneSub * geom := by
    unfold egf
    linear_combination (-expNeg) * hQ
  unfold a sq
  rw [h, map_sub, map_add, map_sub]
  ring

/-- One step of the system: the six values at `n + 1` from those at `n`. -/
theorem step (n : ℕ) (d u g h e t : ℚ)
    (hd : sq (expNeg * geom) n = d) (hu : sq (expNeg * logOneSub) n = u)
    (hg : sq (expNeg * logOneSub * geom) n = g) (hh : sq (logOneSub * geom) n = h)
    (he : sq expNeg n = e) (ht : (n.factorial : ℚ) = t) :
    sq (expNeg * geom) (n + 1) = ((n : ℚ) + 1) * d - e ∧
    sq (expNeg * logOneSub) (n + 1) = -u - d ∧
    sq (expNeg * logOneSub * geom) (n + 1) = ((n : ℚ) + 1) * g - u - d ∧
    sq (logOneSub * geom) (n + 1) = ((n : ℚ) + 1) * h - t ∧
    sq expNeg (n + 1) = -e ∧
    ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * t := by
  subst hd hu hg hh he ht
  refine ⟨shiftD n, shiftU n, shiftG n, shiftH n, sqE_succ n, ?_⟩
  rw [Nat.factorial_succ]
  push_cast
  ring

end A162972Proof

open PowerSeries OMA.S_oeis_a162972 A162972Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a162972.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
'''
lines=[]
lines.append("  obtain ⟨d1, u1, g1, h1, e1, t1⟩ := step m _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl")
for j in range(2,9):
    p=j-1
    lines.append(f"  obtain ⟨d{j}, u{j}, g{j}, h{j}, e{j}, t{j}⟩ := step (m + {p}) _ _ _ _ _ _ d{p} u{p} g{p} h{p} e{p} t{p}")
for i in range(1,8):
    lines.append(f"  have x{i} : m + 8 - {i} = m + {8-i} := by omega")
lines.append("  rw [" + ", ".join(f"x{i}" for i in range(1,8)) + "]")
lines.append("  rw [" + ", ".join(f"a_eq (m + {j})" for j in range(8,0,-1)) + "]")
lines.append("  rw [" + ", ".join(f"d{j}, g{j}, h{j}, e{j}" for j in range(8,0,-1)) + "]")
lines.append("  push_cast")
lines.append("  ring")
proof = head + "\n".join(lines) + "\n"
open(sys.argv[1]+"/statements/%s.lean"%ID,"w").write(stmt)
open(sys.argv[1]+"/proofs/%s.lean"%ID,"w").write(proof)
