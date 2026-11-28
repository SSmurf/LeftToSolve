import OMAStatements.S_oeis_a162972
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
  obtain ⟨d1, u1, g1, h1, e1, t1⟩ := step m _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  obtain ⟨d2, u2, g2, h2, e2, t2⟩ := step (m + 1) _ _ _ _ _ _ d1 u1 g1 h1 e1 t1
  obtain ⟨d3, u3, g3, h3, e3, t3⟩ := step (m + 2) _ _ _ _ _ _ d2 u2 g2 h2 e2 t2
  obtain ⟨d4, u4, g4, h4, e4, t4⟩ := step (m + 3) _ _ _ _ _ _ d3 u3 g3 h3 e3 t3
  obtain ⟨d5, u5, g5, h5, e5, t5⟩ := step (m + 4) _ _ _ _ _ _ d4 u4 g4 h4 e4 t4
  obtain ⟨d6, u6, g6, h6, e6, t6⟩ := step (m + 5) _ _ _ _ _ _ d5 u5 g5 h5 e5 t5
  obtain ⟨d7, u7, g7, h7, e7, t7⟩ := step (m + 6) _ _ _ _ _ _ d6 u6 g6 h6 e6 t6
  obtain ⟨d8, u8, g8, h8, e8, t8⟩ := step (m + 7) _ _ _ _ _ _ d7 u7 g7 h7 e7 t7
  have x1 : m + 8 - 1 = m + 7 := by omega
  have x2 : m + 8 - 2 = m + 6 := by omega
  have x3 : m + 8 - 3 = m + 5 := by omega
  have x4 : m + 8 - 4 = m + 4 := by omega
  have x5 : m + 8 - 5 = m + 3 := by omega
  have x6 : m + 8 - 6 = m + 2 := by omega
  have x7 : m + 8 - 7 = m + 1 := by omega
  rw [x1, x2, x3, x4, x5, x6, x7]
  rw [a_eq (m + 8), a_eq (m + 7), a_eq (m + 6), a_eq (m + 5), a_eq (m + 4), a_eq (m + 3), a_eq (m + 2), a_eq (m + 1)]
  rw [d8, g8, h8, e8, d7, g7, h7, e7, d6, g6, h6, e6, d5, g5, h5, e5, d4, g4, h4, e4, d3, g3, h3, e3, d2, g2, h2, e2, d1, g1, h1, e1]
  push_cast
  ring
