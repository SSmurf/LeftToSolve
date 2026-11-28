import OMAStatements.S_oeis_a055838
import Mathlib

/-!
# Mathar's recurrence for A055838, the diagonal `T(2n+4, n)` of Kimberling's triangle A055830

Let `E = 1 / (1 - X - X^2)`. Column `k` of the triangle has the generating function
`[k = 0] + X^(k+1) (1 + X) E^(k+1)` (`col`, `hC`), so `a(n)` is the coefficient of `X^(n+3)` in
`(1 + X) E^(n+1)`.

For every power series `G`, the coefficient of `X^m` in `X G' - m G` is zero. With
`G = R E^n` for an explicit polynomial `R` of degree 5 (found by solving a linear system), the
series `X G' - (n+3) G` equals `p_0 (1 + X) E^(n+1) + p_1 X (1 + X) E^n + p_2 X^2 (1 + X) E^(n-1)`,
where `p_0, p_1, p_2` are the coefficients of the recurrence. Reading off the coefficient of
`X^(n+3)` gives the claim.
-/

namespace A055830Diagonal

open PowerSeries OMA.S_oeis_a055838

section Columns

variable (C : ℕ → PowerSeries ℚ)

theorem c0 (hC : ∀ k, C k = (if k = 0 then 1 else 0) +
      X * ((if 1 ≤ k then C (k - 1) else 0) - (if k = 1 then 1 else 0) + C k) + X * (X * C k))
    (k : ℕ) : coeff 0 (C k) = if k = 0 then 1 else 0 := by
  have h := congrArg (coeff 0) (hC k)
  rw [h]
  split_ifs <;> simp

theorem c1 (hC : ∀ k, C k = (if k = 0 then 1 else 0) +
      X * ((if 1 ≤ k then C (k - 1) else 0) - (if k = 1 then 1 else 0) + C k) + X * (X * C k))
    (k : ℕ) : coeff 1 (C k) = if k = 0 then 1 else 0 := by
  have h := congrArg (coeff (0 + 1)) (hC k)
  have hj : coeff (0 + 1) ((if k = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have hi : coeff 0 ((if k = 1 then 1 else 0) : PowerSeries ℚ) = if k = 1 then 1 else 0 := by
    split_ifs <;> simp
  have hk : coeff 0 ((if 1 ≤ k then C (k - 1) else 0) : PowerSeries ℚ) =
      if k = 1 then 1 else 0 := by
    split_ifs with h1 h2 h2
    · rw [c0 C hC, if_pos (by omega)]
    · rw [c0 C hC, if_neg (by omega)]
    · omega
    · simp
  rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, map_add, map_sub, hj, hi, hk,
    coeff_zero_X_mul, c0 C hC] at h
  rw [h]
  ring

theorem c2 (hC : ∀ k, C k = (if k = 0 then 1 else 0) +
      X * ((if 1 ≤ k then C (k - 1) else 0) - (if k = 1 then 1 else 0) + C k) + X * (X * C k))
    (m k : ℕ) : coeff (m + 1 + 1) (C k) =
      (if 1 ≤ k then coeff (m + 1) (C (k - 1)) else 0) + coeff (m + 1) (C k) + coeff m (C k) := by
  have h := congrArg (coeff (m + 1 + 1)) (hC k)
  have hj : coeff (m + 1 + 1) ((if k = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have hi : coeff (m + 1) ((if k = 1 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have hk : coeff (m + 1) ((if 1 ≤ k then C (k - 1) else 0) : PowerSeries ℚ) =
      if 1 ≤ k then coeff (m + 1) (C (k - 1)) else 0 := by
    split_ifs <;> simp
  rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, map_add, map_sub,
    hj, hi, hk] at h
  rw [h]
  ring

theorem col (hC : ∀ k, C k = (if k = 0 then 1 else 0) +
      X * ((if 1 ≤ k then C (k - 1) else 0) - (if k = 1 then 1 else 0) + C k) + X * (X * C k))
    (m : ℕ) : ∀ k, coeff m (C k) = (T m k : ℚ) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro k
    have hT : T 0 k = if k = 0 then 1 else 0 := rfl
    rw [c0 C hC, hT]
    split_ifs <;> simp
  | one =>
    intro k
    have hT : T 1 k = if k = 0 then 1 else 0 := rfl
    rw [c1 C hC, hT]
    split_ifs <;> simp
  | more m ih0 ih1 =>
    intro k
    have hT : T (m + 1 + 1) k =
        (if 1 ≤ k then T (m + 1) (k - 1) else 0) + T (m + 1) k + T m k := rfl
    rw [c2 C hC, ih1, ih1, ih0, hT]
    split_ifs <;> simp

end Columns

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

/-- The column series of the triangle. -/
theorem hC (E : PowerSeries ℚ) (hE : E * (1 - X - X ^ 2) = 1) (k : ℕ) :
    (if k = 0 then (1 : PowerSeries ℚ) else 0) + X ^ (k + 1) * (1 + X) * E ^ (k + 1) =
      (if k = 0 then 1 else 0) +
      X * ((if 1 ≤ k then ((if k - 1 = 0 then (1 : PowerSeries ℚ) else 0) +
        X ^ (k - 1 + 1) * (1 + X) * E ^ (k - 1 + 1)) else 0) - (if k = 1 then 1 else 0) +
        ((if k = 0 then (1 : PowerSeries ℚ) else 0) + X ^ (k + 1) * (1 + X) * E ^ (k + 1))) +
      X * (X * ((if k = 0 then (1 : PowerSeries ℚ) else 0) + X ^ (k + 1) * (1 + X) * E ^ (k + 1))) := by
  rcases k with _ | _ | k
  · norm_num
    linear_combination (X * (1 + X)) * hE
  · norm_num
    linear_combination (X ^ 2 * (1 + X) * E) * hE
  · have e1 : ¬ (k + 1 + 1 = 0) := by omega
    have e2 : (1 ≤ k + 1 + 1) := by omega
    have e3 : ¬ (k + 1 + 1 - 1 = 0) := by omega
    have e4 : ¬ (k + 1 + 1 = 1) := by omega
    have e5 : k + 1 + 1 - 1 + 1 = k + 2 := by omega
    rw [if_neg e1, if_pos e2, if_neg e3, if_neg e4, e5]
    linear_combination (X ^ (k + 3) * (1 + X) * E ^ (k + 2)) * hE

/-- The exact-derivative identity behind the recurrence. -/
theorem key (E : PowerSeries ℚ) (hE : E * (1 - X - X ^ 2) = 1) (k : ℕ) :
    ∃ G : PowerSeries ℚ, X * d⁄dX ℚ G - ((k + 5 : ℕ) : PowerSeries ℚ) * G =
      (((1) * (5 * ((k : ℤ) + 2) * (((k : ℤ) + 2) + 3) * (((k : ℤ) + 2) - 1)) : ℤ) : PowerSeries ℚ) * ((1 + X) * E ^ (k + 3)) +
      (((1) * -(2 * (((k : ℤ) + 2) - 1) * (11 * ((k : ℤ) + 2) + 8) * (((k : ℤ) + 2) + 2)) : ℤ) : PowerSeries ℚ) * (X * ((1 + X) * E ^ (k + 2))) +
      (((1) * -(3 * (3 * ((k : ℤ) + 2) - 1) * (3 * ((k : ℤ) + 2) - 2) * (((k : ℤ) + 2) + 1)) : ℤ) : PowerSeries ℚ) * (X * (X * ((1 + X) * E ^ (k + 1)))) := by
  have hDE : d⁄dX ℚ E = E ^ 2 * (1 + 2 * X) := by
    have h := congrArg (d⁄dX ℚ) hE
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
    linear_combination E * h - (d⁄dX ℚ E) * hE
  have hDR : d⁄dX ℚ
      (-9 * X ^ 5 * (k : PowerSeries ℚ) ^ 2 - 42 * X ^ 5 * (k : PowerSeries ℚ) - 45 * X ^ 5 - 21 *
      X ^ 4 * (k : PowerSeries ℚ) ^ 2 - 93 * X ^ 4 * (k : PowerSeries ℚ) - 90 * X ^ 4 + 2 * X ^ 3
      * (k : PowerSeries ℚ) ^ 2 + 11 * X ^ 3 * (k : PowerSeries ℚ) + 15 * X ^ 3 + 26 * X ^ 2 * (k
      : PowerSeries ℚ) ^ 2 + 110 * X ^ 2 * (k : PowerSeries ℚ) + 90 * X ^ 2 + 7 * X * (k :
      PowerSeries ℚ) ^ 2 + 37 * X * (k : PowerSeries ℚ) + 30 * X - 5 * (k : PowerSeries ℚ) ^ 2 -
      15 * (k : PowerSeries ℚ) - 10) =
        -45 * X ^ 4 * (k : PowerSeries ℚ) ^ 2 - 210 * X ^ 4 * (k : PowerSeries ℚ) - 225 * X ^ 4 -
        84 * X ^ 3 * (k : PowerSeries ℚ) ^ 2 - 372 * X ^ 3 * (k : PowerSeries ℚ) - 360 * X ^ 3 + 6
        * X ^ 2 * (k : PowerSeries ℚ) ^ 2 + 33 * X ^ 2 * (k : PowerSeries ℚ) + 45 * X ^ 2 + 52 * X
        * (k : PowerSeries ℚ) ^ 2 + 220 * X * (k : PowerSeries ℚ) + 180 * X + 7 * (k : PowerSeries
        ℚ) ^ 2 + 37 * (k : PowerSeries ℚ) + 30 := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Derivation.map_natCast, derivative_X, Nat.reduceSub, pow_one,
      Nat.cast_ofNat]
    ring
  refine ⟨
      (-9 * X ^ 5 * (k : PowerSeries ℚ) ^ 2 - 42 * X ^ 5 * (k : PowerSeries ℚ) - 45 * X ^ 5 - 21 *
      X ^ 4 * (k : PowerSeries ℚ) ^ 2 - 93 * X ^ 4 * (k : PowerSeries ℚ) - 90 * X ^ 4 + 2 * X ^ 3
      * (k : PowerSeries ℚ) ^ 2 + 11 * X ^ 3 * (k : PowerSeries ℚ) + 15 * X ^ 3 + 26 * X ^ 2 * (k
      : PowerSeries ℚ) ^ 2 + 110 * X ^ 2 * (k : PowerSeries ℚ) + 90 * X ^ 2 + 7 * X * (k :
      PowerSeries ℚ) ^ 2 + 37 * X * (k : PowerSeries ℚ) + 30 * X - 5 * (k : PowerSeries ℚ) ^ 2 -
      15 * (k : PowerSeries ℚ) - 10) * E ^ (k + 2), ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow, hDR, hDE]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  linear_combination (E ^ (k + 1) * (18 * E * X ^ 5 * (k : PowerSeries ℚ) ^ 3 + 120 * E * X ^ 5
    * (k : PowerSeries ℚ) ^ 2 + 258 * E * X ^ 5 * (k : PowerSeries ℚ) + 180 * E * X ^ 5 + 33 * E *
    X ^ 4 * (k : PowerSeries ℚ) ^ 3 + 210 * E * X ^ 4 * (k : PowerSeries ℚ) ^ 2 + 423 * E * X ^ 4
    * (k : PowerSeries ℚ) + 270 * E * X ^ 4 + 2 * E * X ^ 3 * (k : PowerSeries ℚ) ^ 3 + 15 * E * X
    ^ 3 * (k : PowerSeries ℚ) ^ 2 + 37 * E * X ^ 3 * (k : PowerSeries ℚ) + 30 * E * X ^ 3 - 23 * E
    * X ^ 2 * (k : PowerSeries ℚ) ^ 3 - 144 * E * X ^ 2 * (k : PowerSeries ℚ) ^ 2 - 271 * E * X ^
    2 * (k : PowerSeries ℚ) - 150 * E * X ^ 2 - 15 * E * X * (k : PowerSeries ℚ) ^ 3 - 105 * E * X
    * (k : PowerSeries ℚ) ^ 2 - 210 * E * X * (k : PowerSeries ℚ) - 120 * E * X - 5 * E * (k :
    PowerSeries ℚ) ^ 3 - 40 * E * (k : PowerSeries ℚ) ^ 2 - 85 * E * (k : PowerSeries ℚ) - 50 * E
    - 27 * X ^ 3 * (k : PowerSeries ℚ) ^ 3 - 162 * X ^ 3 * (k : PowerSeries ℚ) ^ 2 - 303 * X ^ 3 *
    (k : PowerSeries ℚ) - 180 * X ^ 3 - 27 * X ^ 2 * (k : PowerSeries ℚ) ^ 3 - 162 * X ^ 2 * (k :
    PowerSeries ℚ) ^ 2 - 303 * X ^ 2 * (k : PowerSeries ℚ) - 180 * X ^ 2)) * hE

end A055830Diagonal

open PowerSeries OMA.S_oeis_a055838 A055830Diagonal in
theorem OMA.solution : type_of% @OMA.S_oeis_a055838.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hE : (1 - X - X ^ 2 : PowerSeries ℚ)⁻¹ * (1 - X - X ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  generalize (1 - X - X ^ 2 : PowerSeries ℚ)⁻¹ = E at hE
  have ha : ∀ j : ℕ, ((a j : ℤ) : ℚ) = coeff (j + 3) ((1 + X) * E ^ (j + 1)) := by
    intro j
    have h := col _ (hC E hE) (2 * j + 4) j
    have h0 : coeff (2 * j + 4) ((if j = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
      split_ifs <;> simp [coeff_one]
    rw [map_add, h0, zero_add, mul_assoc, coeff_X_pow_mul', if_pos (by omega)] at h
    have e : 2 * j + 4 - (j + 1) = j + 3 := by omega
    rw [e] at h
    show (((T (2 * j + 4) j : ℕ) : ℤ) : ℚ) = _
    rw [h]
    push_cast
    rfl
  obtain ⟨G, hG⟩ := key E hE k
  have h := congrArg (coeff (k + 5)) hG
  rw [map_sub, coeff_theta, cnat, sub_self, map_add, map_add,
    cn, cn, cn, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul] at h
  have h2 : ((a (k + 2) : ℤ) : ℚ) = coeff (k + 5) ((1 + X) * E ^ (k + 3)) := ha (k + 2)
  have h1 : ((a (k + 1) : ℤ) : ℚ) = coeff (k + 4) ((1 + X) * E ^ (k + 2)) := ha (k + 1)
  have h0 : ((a k : ℤ) : ℚ) = coeff (k + 3) ((1 + X) * E ^ (k + 1)) := ha k
  rw [← h2, ← h1, ← h0] at h
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  rw [e1, e2]
  apply Int.cast_injective (α := ℚ)
  push_cast
  push_cast at h
  have hmu : (1 : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmu
  linear_combination -h
