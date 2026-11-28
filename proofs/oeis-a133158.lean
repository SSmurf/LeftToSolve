import OMAStatements.S_oeis_a133158
import Mathlib

/-!
# Mathar's recurrence for A133158

Let `S`, `C` be the exponential generating functions of `b` (A026641) and of the central
binomial coefficients, and `E = exp(x)^2`. Two binomial transforms multiply the e.g.f. by `E`,
so the e.g.f. of `a` is `A = S E` (`hA`); put `B = C E`.

* Pascal's rule gives `4 b(n+1) + 2 b(n) = 3 C(2n+2, n+1)` (`b_rec`), i.e. `4 S' + 2 S = 3 C'`,
  hence `4 A' - 6 A = 3 B' - 6 B` (`Q1`).
* `(n+1) C(2n+2,n+1) = 2 (2n+1) C(2n,n)` is `x^2 C'' + x C' = x (4 x C' + 2 C)`, which becomes a
  second order equation for `B` (`Q2`).

Reading off coefficients gives `q1` and `r2` for `a(n)` and `β(n) = n! [x^n] B`, and the
recurrence is a linear combination of five instances of them.
-/

namespace A133158Proof

open PowerSeries OMA.S_oeis_a133158

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem th1 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem th2 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ f)) = (m : ℚ) * ((m : ℚ) - 1) * coeff m f := by
  rcases m with _ | _ | m
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul', if_pos (by omega)]
    have e : m + 1 + 1 - 2 = m := by omega
    rw [e, coeff_derivative, coeff_derivative]
    push_cast
    ring

/-! ### The recurrence of A026641 -/

theorem T_rec (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * ((n + 1 + k).choose k : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n + k).choose k : ℤ)
        + (-1) ^ (n + 1) * 3 * ((2 * n + 1).choose n : ℤ) := by
  have h1 : ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * ((n + 1 + k).choose k : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (k + 1) * ((n + 1 + k + 1).choose (k + 1) : ℤ) + 1 := by
    rw [Finset.sum_range_succ']
    simp [add_assoc]
  have h2 : ∀ k, ((n + 1 + k + 1).choose (k + 1) : ℤ) =
      ((n + 1 + k).choose k : ℤ) + ((n + 1 + k).choose (k + 1) : ℤ) := by
    intro k
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have h3 : ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * ((n + k).choose k : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (k + 1) * ((n + 1 + k).choose (k + 1) : ℤ) + 1 := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show n + (k + 1) = n + 1 + k by ring]
  have h4 : ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * ((n + k).choose k : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n + k).choose k : ℤ)
        + (-1 : ℤ) ^ (n + 1) * ((n + (n + 1)).choose (n + 1) : ℤ) :=
    Finset.sum_range_succ _ (n + 1)
  have h5 : ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * ((n + 1 + k).choose k : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n + 1 + k).choose k : ℤ)
        + (-1 : ℤ) ^ (n + 1) * ((n + 1 + (n + 1)).choose (n + 1) : ℤ) :=
    Finset.sum_range_succ _ (n + 1)
  have h6 : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (k + 1) * ((n + 1 + k + 1).choose (k + 1) : ℤ) =
      -∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n + 1 + k).choose k : ℤ)
        + ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (k + 1) * ((n + 1 + k).choose (k + 1) : ℤ) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h2 k, pow_succ]
    ring
  have e1 : ((n + (n + 1)).choose (n + 1) : ℤ) = ((2 * n + 1).choose n : ℤ) := by
    have e : n + (n + 1) = 2 * n + 1 := by ring
    rw [e, Nat.choose_symm_half]
  have e2 : ((n + 1 + (n + 1)).choose (n + 1) : ℤ) = 2 * ((2 * n + 1).choose n : ℤ) := by
    have e : n + 1 + (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, Nat.choose_succ_succ, Nat.choose_symm_half]
    push_cast
    ring
  rw [e1] at h4
  rw [e2] at h5
  linear_combination h1 + h6 - h3 + h4 + h5

theorem b_rec (n : ℕ) : 4 * b (n + 1) + 2 * b n = 3 * (Nat.centralBinom (n + 1) : ℤ) := by
  have hT := T_rec n
  have hs : ((-1 : ℤ) ^ n) * ((-1) ^ n) = 1 := by
    rw [← mul_pow]
    norm_num
  have hc : (Nat.centralBinom (n + 1) : ℤ) = 2 * ((2 * n + 1).choose n : ℤ) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, Nat.choose_succ_succ, Nat.choose_symm_half]
    push_cast
    ring
  unfold b
  rw [hc]
  simp only [pow_succ] at hT ⊢
  linear_combination (-2 * (-1 : ℤ) ^ n) * hT + (6 * ((2 * n + 1).choose n : ℤ)) * hs

/-! ### Exponential generating functions -/

/-- `exp(x)`. -/
noncomputable def E1 : PowerSeries ℚ := mk fun k => 1 / (k.factorial : ℚ)

/-- The e.g.f. of `b`. -/
noncomputable def Sser : PowerSeries ℚ := mk fun k => ((b k : ℤ) : ℚ) / (k.factorial : ℚ)

/-- The e.g.f. of the central binomial coefficients. -/
noncomputable def Cser : PowerSeries ℚ :=
  mk fun k => (Nat.centralBinom k : ℚ) / (k.factorial : ℚ)

theorem egf_bt (f : ℕ → ℤ) :
    (mk fun n => ((binomialTransform f n : ℤ) : ℚ) / (n.factorial : ℚ)) =
      (mk fun n => ((f n : ℤ) : ℚ) / (n.factorial : ℚ)) * E1 := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [binomialTransform, E1, coeff_mk]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h := Nat.choose_mul_factorial_mul_factorial hk'
  have hq : ((n.choose k : ℚ)) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast h
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h4 : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  rw [← hq]
  field_simp

theorem hA : (mk fun n => ((a n : ℤ) : ℚ) / (n.factorial : ℚ)) = Sser * (E1 * E1) := by
  unfold a
  rw [egf_bt, egf_bt, mul_assoc]
  rfl

theorem dE1 : d⁄dX ℚ E1 = E1 := by
  ext n
  rw [coeff_derivative]
  simp only [E1, coeff_mk, Nat.factorial_succ]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem dmul (f : PowerSeries ℚ) :
    d⁄dX ℚ (f * (E1 * E1)) = (d⁄dX ℚ f + f + f) * (E1 * E1) := by
  rw [Derivation.leibniz, Derivation.leibniz, dE1, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem P1 : ((4 : ℤ) : PowerSeries ℚ) * d⁄dX ℚ Sser + ((2 : ℤ) : PowerSeries ℚ) * Sser =
    ((3 : ℤ) : PowerSeries ℚ) * d⁄dX ℚ Cser := by
  ext n
  rw [map_add, cn, cn, cn, coeff_derivative, coeff_derivative]
  simp only [Sser, Cser, coeff_mk, Nat.factorial_succ]
  have hb : (((4 * b (n + 1) + 2 * b n : ℤ)) : ℚ) = ((3 * (Nat.centralBinom (n + 1) : ℤ) : ℤ) : ℚ) := by
    rw [b_rec]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast at hb ⊢
  field_simp
  linear_combination hb

theorem P2 : X ^ 2 * d⁄dX ℚ (d⁄dX ℚ Cser) + X * d⁄dX ℚ Cser =
    X * (((4 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ Cser) + ((2 : ℤ) : PowerSeries ℚ) * Cser) := by
  ext m
  rcases m with _ | m
  · simp
  · rw [map_add, th2, th1, coeff_succ_X_mul, map_add, cn, cn, th1]
    simp only [Cser, coeff_mk, Nat.factorial_succ]
    have hc : (((m + 1) * Nat.centralBinom (m + 1) : ℕ) : ℚ) =
        ((2 * (2 * m + 1) * Nat.centralBinom m : ℕ) : ℚ) := by
      rw [Nat.succ_mul_centralBinom_succ]
    have h : (m.factorial : ℚ) ≠ 0 := by positivity
    have h1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    push_cast at hc ⊢
    field_simp
    linear_combination hc

theorem Q1 : ((4 : ℤ) : PowerSeries ℚ) * d⁄dX ℚ (Sser * (E1 * E1))
      - ((6 : ℤ) : PowerSeries ℚ) * (Sser * (E1 * E1)) =
    ((3 : ℤ) : PowerSeries ℚ) * d⁄dX ℚ (Cser * (E1 * E1))
      - ((6 : ℤ) : PowerSeries ℚ) * (Cser * (E1 * E1)) := by
  rw [dmul, dmul]
  have h := P1
  push_cast at h ⊢
  linear_combination (E1 * E1) * h

theorem Q2 : (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ (Cser * (E1 * E1))) + X * d⁄dX ℚ (Cser * (E1 * E1)))
      + X * (((-8 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ (Cser * (E1 * E1)))
        + ((-4 : ℤ) : PowerSeries ℚ) * (Cser * (E1 * E1)))
      + X * (X * (((12 : ℤ) : PowerSeries ℚ) * (Cser * (E1 * E1)))) = 0 := by
  have h2 : d⁄dX ℚ (d⁄dX ℚ (Cser * (E1 * E1))) =
      (d⁄dX ℚ (d⁄dX ℚ Cser) + d⁄dX ℚ Cser + d⁄dX ℚ Cser
        + (d⁄dX ℚ Cser + Cser + Cser) + (d⁄dX ℚ Cser + Cser + Cser)) * (E1 * E1) := by
    rw [dmul, dmul]
    simp only [map_add]
  rw [h2, dmul]
  have h := P2
  push_cast at h ⊢
  linear_combination (E1 * E1) * h

/-! ### The two sequence relations -/

/-- `n! [x^n] (C E)`. -/
noncomputable def β (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n (Cser * (E1 * E1))

theorem ha (n : ℕ) : ((a n : ℤ) : ℚ) = (n.factorial : ℚ) * coeff n (Sser * (E1 * E1)) := by
  rw [← hA, coeff_mk]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem q1 (n : ℕ) :
    4 * ((a (n + 1) : ℤ) : ℚ) - 6 * ((a n : ℤ) : ℚ) = 3 * β (n + 1) - 6 * β n := by
  have hc := congrArg (coeff n) Q1
  rw [map_sub, map_sub, cn, cn, cn, cn, coeff_derivative, coeff_derivative] at hc
  rw [ha, ha, β, β, Nat.factorial_succ]
  push_cast at hc ⊢
  linear_combination (n.factorial : ℚ) * hc

theorem r2 (n : ℕ) :
    ((n : ℚ) + 2) * β (n + 2) - (8 * ((n : ℚ) + 2) - 4) * β (n + 1)
      + 12 * ((n : ℚ) + 1) * β n = 0 := by
  have hc := congrArg (coeff (n + 2)) Q2
  simp only [map_add, cn, ↓th1, ↓th2, coeff_succ_X_mul, map_zero] at hc
  rw [β, β, β, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  push_cast at hc ⊢
  linear_combination (((n : ℚ) + 1) * (n.factorial : ℚ)) * hc

end A133158Proof

open PowerSeries OMA.S_oeis_a133158 A133158Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a133158.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : m + 3 - 2 = m + 1 := by omega
  have e3 : m + 3 - 3 = m := by omega
  rw [e1, e2, e3]
  have h0 := q1 m
  have h1 := q1 (m + 1)
  have h2 := q1 (m + 2)
  have h3 := r2 m
  have h4 := r2 (m + 1)
  apply Int.cast_injective (α := ℚ)
  push_cast at h0 h1 h2 h3 h4 ⊢
  linear_combination (6 * (m : ℚ) + 6) * h0 + (-4 * (m : ℚ) - 9) * h1
    + ((m : ℚ) / 2 + 3 / 2) * h2 - 3 * h3 + (3 / 2 : ℚ) * h4
