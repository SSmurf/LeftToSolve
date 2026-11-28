import OMAStatements.S_oeis_a082397
import Mathlib

/-!
# Mathar's recurrence for A082397

Write `Q = 1 + X^2`, `D = 1 - X + X^2` and `E = 1 / Q`. Since
`binomial(k, floor((k-1)/2))` is the coefficient of `X^(k+2)` in `(1 + X) Q^k` (`ck`), the
binomial theorem gives

  `a(n) = (-1)^(n+1) [X^(n+2)] (1 + X) E D^(n+1) - 1`   (`ha`).

For every power series `G`, the coefficient of `X^m` in `X G' - m G` is zero. With
`G = R D^(n-1)` for an explicit cubic `R`, `X G' - (n+2) G` is `n - 1` times the combination of the
series `X^j (1 + X) E D^(n+1-j)` that corresponds to the recurrence (`key`). The constant
sequence `1` satisfies the recurrence too, which accounts for the `- 1`.
-/

namespace A082397Proof

open PowerSeries OMA.S_oeis_a082397

theorem coeff_theta (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem cnat (c : ℕ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem D_ofNat (n : ℕ) [n.AtLeastTwo] :
    d⁄dX ℚ (no_index (OfNat.ofNat n) : PowerSeries ℚ) = 0 := by
  have h := (d⁄dX ℚ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)).map_natCast (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

/-- The coefficients of `(1 + X^2)^k`. -/
theorem cQ (k i : ℕ) : coeff i ((1 + X ^ 2 : PowerSeries ℚ) ^ k) =
    if 2 ∣ i then (k.choose (i / 2) : ℚ) else 0 := by
  have h : (1 + X ^ 2 : PowerSeries ℚ) ^ k = expand 2 two_ne_zero
      (((1 + Polynomial.X : Polynomial ℚ) ^ k : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, map_pow,
      map_add, map_one, expand_X]
  rw [h, coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem ck (k : ℕ) (hk : 1 ≤ k) :
    coeff (k + 2) ((1 + X) * (1 + X ^ 2 : PowerSeries ℚ) ^ k) = (k.choose ((k - 1) / 2) : ℚ) := by
  rw [add_mul, one_mul, map_add, coeff_succ_X_mul, cQ, cQ]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have e1 : 2 ∣ 2 * m + 2 := by omega
    have e2 : ¬ 2 ∣ 2 * m + 1 := by omega
    have e3 : (2 * m + 2) / 2 = m + 1 := by omega
    have e4 : (2 * m - 1) / 2 = m - 1 := by omega
    have e5 : (2 * m).choose (m + 1) = (2 * m).choose (m - 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [if_pos e1, if_neg e2, e3, e4, add_zero, e5]
  · have e1 : ¬ 2 ∣ 2 * m + 1 + 2 := by omega
    have e2 : 2 ∣ 2 * m + 1 + 1 := by omega
    have e3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have e4 : (2 * m + 1 - 1) / 2 = m := by omega
    have e5 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [if_neg e1, if_pos e2, e3, e4, zero_add, e5]

theorem icc_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- The binomial theorem, with the first two terms split off. -/
theorem QS (m : ℕ) :
    (1 + X ^ 2 : PowerSeries ℚ) * ∑ j ∈ Finset.range m,
      ((((-1 : ℤ) ^ (j + 1 + 1) * ((m + 1).choose (j + 1 + 1) : ℤ) : ℤ)) : PowerSeries ℚ) *
        (X ^ (m - (j + 1)) * (1 + X ^ 2) ^ (j + 1)) =
      (X - (1 + X ^ 2)) ^ (m + 1) + ((m + 1 : ℕ) : PowerSeries ℚ) * (1 + X ^ 2) * X ^ m
        - X ^ (m + 1) := by
  have hb := add_pow (-(1 + X ^ 2) : PowerSeries ℚ) X (m + 1)
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hb
  have e : ∑ j ∈ Finset.range m, (-(1 + X ^ 2) : PowerSeries ℚ) ^ (j + 1 + 1) *
      X ^ (m + 1 - (j + 1 + 1)) * (((m + 1).choose (j + 1 + 1) : ℕ) : PowerSeries ℚ) =
      (1 + X ^ 2 : PowerSeries ℚ) * ∑ j ∈ Finset.range m,
      ((((-1 : ℤ) ^ (j + 1 + 1) * ((m + 1).choose (j + 1 + 1) : ℤ) : ℤ)) : PowerSeries ℚ) *
        (X ^ (m - (j + 1)) * (1 + X ^ 2) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have e1 : m + 1 - (j + 1 + 1) = m - (j + 1) := by omega
    rw [e1, neg_pow]
    push_cast
    ring
  rw [e] at hb
  have h1 : (m + 1).choose (0 + 1) = m + 1 := by simp
  have h0 : (m + 1).choose 0 = 1 := by simp
  have h2 : m + 1 - (0 + 1) = m := by omega
  rw [h1, h0, h2] at hb
  push_cast at hb ⊢
  linear_combination -hb

theorem mulE (E S T : PowerSeries ℚ) (hE : E * (1 + X ^ 2) = 1) (h : (1 + X ^ 2) * S = T) :
    (1 + X) * S = (1 + X) * E * T := by
  rw [← h]
  linear_combination (-(1 + X) * S) * hE

/-- `a(m)` as a coefficient. -/
theorem ha (E : PowerSeries ℚ) (hE : E * (1 + X ^ 2) = 1) (m : ℕ) :
    ((a m : ℤ) : ℚ) =
      ((-1 : ℤ) ^ (m + 1) : ℤ) * coeff (m + 2) ((1 + X) * E * (1 - X + X ^ 2) ^ (m + 1)) - 1 := by
  have hE0 : coeff 0 E = 1 := by
    have h := congrArg (coeff 0) hE
    simpa using h
  have hE1 : coeff 1 E = 0 := by
    have h := congrArg (coeff 1) hE
    rw [mul_add, mul_one, map_add, coeff_mul_X_pow', if_neg (by norm_num), add_zero, coeff_one,
      if_neg (by norm_num)] at h
    exact h
  have hcoef : ∀ k ∈ Finset.Icc 1 m, ((k.choose ((k - 1) / 2) : ℕ) : ℚ) =
      coeff (m + 2) (X ^ (m - k) * ((1 + X) * (1 + X ^ 2 : PowerSeries ℚ) ^ k)) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    rw [coeff_X_pow_mul', if_pos (by omega)]
    have e : m + 2 - (m - k) = k + 2 := by omega
    rw [e, ck k h1]
  have h1 : ((a m : ℤ) : ℚ) = coeff (m + 2) ((1 + X) * ∑ k ∈ Finset.Icc 1 m,
      ((((-1 : ℤ) ^ (k + 1) * ((m + 1).choose (k + 1) : ℤ) : ℤ)) : PowerSeries ℚ) *
        (X ^ (m - k) * (1 + X ^ 2) ^ k)) := by
    unfold a
    push_cast
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hcoef k hk]
    have e : (1 + X) * (((-1 : PowerSeries ℚ) ^ (k + 1) * ((m + 1).choose (k + 1) : PowerSeries ℚ)) *
        (X ^ (m - k) * (1 + X ^ 2) ^ k)) =
        ((((-1 : ℤ) ^ (k + 1) * ((m + 1).choose (k + 1) : ℤ) : ℤ)) : PowerSeries ℚ) *
        (X ^ (m - k) * ((1 + X) * (1 + X ^ 2) ^ k)) := by
      push_cast
      ring
    rw [e, cn]
    push_cast
    ring
  rw [icc_range, mulE E _ _ hE (QS m)] at h1
  have hneg : (X - (1 + X ^ 2) : PowerSeries ℚ) ^ (m + 1) =
      (-1) ^ (m + 1) * (1 - X + X ^ 2) ^ (m + 1) := by
    have e : (X - (1 + X ^ 2) : PowerSeries ℚ) = -(1 - X + X ^ 2) := by ring
    rw [e, neg_pow]
  have e3 : (1 + X) * E * ((X - (1 + X ^ 2)) ^ (m + 1) +
      ((m + 1 : ℕ) : PowerSeries ℚ) * (1 + X ^ 2) * X ^ m - X ^ (m + 1)) =
      ((((-1 : ℤ) ^ (m + 1) : ℤ)) : PowerSeries ℚ) * ((1 + X) * E * (1 - X + X ^ 2) ^ (m + 1)) +
        ((m + 1 : ℕ) : PowerSeries ℚ) * (X ^ m * (1 + X)) - X ^ (m + 1) * (E + X * E) := by
    rw [hneg]
    push_cast
    linear_combination (((m : PowerSeries ℚ) + 1) * X ^ m * (1 + X)) * hE
  have z2 : coeff 2 (1 + X : PowerSeries ℚ) = 0 := by
    rw [map_add, coeff_one, coeff_X]
    norm_num
  have z1 : coeff (0 + 1) (X * E) = coeff 0 E := coeff_succ_X_mul 0 E
  rw [e3, map_sub, map_add, cn, cnat, coeff_X_pow_mul', if_pos (by omega), coeff_X_pow_mul',
    if_pos (by omega)] at h1
  have e4 : m + 2 - m = 2 := by omega
  have e5 : m + 2 - (m + 1) = 1 := by omega
  rw [e4, e5, z2, map_add, hE1, z1, hE0] at h1
  rw [h1]
  ring

/-- The exact-derivative identity behind the recurrence. -/
theorem key (E : PowerSeries ℚ) (hE : E * (1 + X ^ 2) = 1) (k : ℕ) :
    ∃ G : PowerSeries ℚ, X * d⁄dX ℚ G - ((k + 6 : ℕ) : PowerSeries ℚ) * G =
      (((((k : ℤ) + 3) * ((k : ℤ) + 6) : ℤ)) : PowerSeries ℚ) *
        ((1 + X) * E * (1 - X + X ^ 2) ^ (k + 5)) +
      (((((k : ℤ) + 3) * (3 * (k : ℤ) + 14) : ℤ)) : PowerSeries ℚ) *
        (X * ((1 + X) * E * (1 - X + X ^ 2) ^ (k + 4))) +
      (((-(((k : ℤ) + 3) * ((k : ℤ) + 4)) : ℤ)) : PowerSeries ℚ) *
        (X * (X * ((1 + X) * E * (1 - X + X ^ 2) ^ (k + 3)))) +
      (((-(((k : ℤ) + 3) * (3 * (k : ℤ) + 12)) : ℤ)) : PowerSeries ℚ) *
        (X * (X * (X * ((1 + X) * E * (1 - X + X ^ 2) ^ (k + 2))))) := by
  have hDD : d⁄dX ℚ (1 - X + X ^ 2 : PowerSeries ℚ) = -1 + 2 * X := by
    simp only [Derivation.leibniz_pow, map_add, map_sub, Derivation.map_one_eq_zero, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have hDR : d⁄dX ℚ (((k : PowerSeries ℚ) + 6) * X ^ 3 + ((k : PowerSeries ℚ) + 3) * X ^ 2
      - ((k : PowerSeries ℚ) + 3) * X - ((k : PowerSeries ℚ) + 3)) =
      3 * ((k : PowerSeries ℚ) + 6) * X ^ 2 + 2 * ((k : PowerSeries ℚ) + 3) * X
        - ((k : PowerSeries ℚ) + 3) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Derivation.map_natCast, derivative_X, Nat.reduceSub, pow_one,
      Nat.cast_ofNat]
    ring
  refine ⟨(((k : PowerSeries ℚ) + 6) * X ^ 3 + ((k : PowerSeries ℚ) + 3) * X ^ 2
      - ((k : PowerSeries ℚ) + 3) * X - ((k : PowerSeries ℚ) + 3)) * (1 - X + X ^ 2) ^ (k + 3), ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow, hDR, hDD]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  linear_combination (-((1 - X + X ^ 2) ^ (k + 2)) *
    ((k : PowerSeries ℚ) ^ 2 * X ^ 5 + (k : PowerSeries ℚ) ^ 2 * X ^ 4
      - 2 * (k : PowerSeries ℚ) ^ 2 * X ^ 3 - 2 * (k : PowerSeries ℚ) ^ 2 * X ^ 2
      + (k : PowerSeries ℚ) ^ 2 * X + (k : PowerSeries ℚ) ^ 2 + 9 * (k : PowerSeries ℚ) * X ^ 5
      + 5 * (k : PowerSeries ℚ) * X ^ 4 - 12 * (k : PowerSeries ℚ) * X ^ 3
      - 12 * (k : PowerSeries ℚ) * X ^ 2 + 5 * (k : PowerSeries ℚ) * X + 9 * (k : PowerSeries ℚ)
      + 18 * X ^ 5 + 6 * X ^ 4 - 18 * X ^ 3 - 18 * X ^ 2 + 6 * X + 18)) * hE

end A082397Proof

open PowerSeries OMA.S_oeis_a082397 A082397Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a082397.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hE : (1 + X ^ 2 : PowerSeries ℚ)⁻¹ * (1 + X ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  generalize (1 + X ^ 2 : PowerSeries ℚ)⁻¹ = E at hE
  obtain ⟨G, hG⟩ := key E hE k
  have h := congrArg (coeff (k + 6)) hG
  rw [map_sub, coeff_theta, cnat, sub_self, map_add, map_add, map_add, cn, cn, cn, cn,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_succ_X_mul] at h
  have h4 := ha E hE (k + 4)
  have h3 := ha E hE (k + 3)
  have h2 := ha E hE (k + 2)
  have h1 := ha E hE (k + 1)
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  rw [e1, e2, e3]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [h4, h3, h2, h1]
  push_cast at h ⊢
  have hmu : ((k : ℚ) + 3) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmu
  linear_combination ((-1 : ℚ) ^ k) * h
