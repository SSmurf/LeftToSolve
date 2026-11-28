import OMAStatements.S_oeis_a055837
import Mathlib

/-!
# Mathar's recurrence for A055837, the diagonal `T(2n+3, n)` of Kimberling's triangle A055830

Let `E = 1 / (1 - X - X^2)`. Column `k` of the triangle has the generating function
`[k = 0] + X^(k+1) (1 + X) E^(k+1)` (`col`, `hC`), so `a(n)` is the coefficient of `X^(n+2)` in
`(1 + X) E^(n+1)`.

For every power series `G`, the coefficient of `X^m` in `X G' - m G` is zero. With
`G = R E^n` for an explicit polynomial `R` of degree 5 (found by solving a linear system), the
series `X G' - (n+2) G` equals `p_0 (1 + X) E^(n+1) + p_1 X (1 + X) E^n + p_2 X^2 (1 + X) E^(n-1)`,
where `p_0, p_1, p_2` are the coefficients of the recurrence. Reading off the coefficient of
`X^(n+2)` gives the claim.
-/

namespace A055830Diagonal

open PowerSeries OMA.S_oeis_a055837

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
    ∃ G : PowerSeries ℚ, X * d⁄dX ℚ G - ((k + 4 : ℕ) : PowerSeries ℚ) * G =
      ((((k : ℤ) + 1) * (5 * ((k : ℤ) + 2) * (((k : ℤ) + 2) + 2) * (11 * ((k : ℤ) + 2) - 4)) : ℤ) : PowerSeries ℚ) * ((1 + X) * E ^ (k + 3)) +
      ((((k : ℤ) + 1) * ((-242 * ((k : ℤ) + 2) ^ 3 - 330 * ((k : ℤ) + 2) ^ 2 + 29 * ((k : ℤ) + 2) + 42)) : ℤ) : PowerSeries ℚ) * (X * ((1 + X) * E ^ (k + 2))) +
      ((((k : ℤ) + 1) * -(3 * (3 * ((k : ℤ) + 2) - 1) * (11 * ((k : ℤ) + 2) + 7) * (3 * ((k : ℤ) + 2) - 2)) : ℤ) : PowerSeries ℚ) * (X * (X * ((1 + X) * E ^ (k + 1)))) := by
  have hDE : d⁄dX ℚ E = E ^ 2 * (1 + 2 * X) := by
    have h := congrArg (d⁄dX ℚ) hE
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
    linear_combination E * h - (d⁄dX ℚ E) * hE
  have hDR : d⁄dX ℚ
      (-99 * X ^ 5 * (k : PowerSeries ℚ) ^ 3 - 558 * X ^ 5 * (k : PowerSeries ℚ) ^ 2 - 1003 * X ^
      5 * (k : PowerSeries ℚ) - 580 * X ^ 5 - 231 * X ^ 4 * (k : PowerSeries ℚ) ^ 3 - 1258 * X ^ 4
      * (k : PowerSeries ℚ) ^ 2 - 2151 * X ^ 4 * (k : PowerSeries ℚ) - 1160 * X ^ 4 + 22 * X ^ 3 *
      (k : PowerSeries ℚ) ^ 3 + 146 * X ^ 3 * (k : PowerSeries ℚ) ^ 2 + 320 * X ^ 3 * (k :
      PowerSeries ℚ) + 232 * X ^ 3 + 286 * X ^ 2 * (k : PowerSeries ℚ) ^ 3 + 1535 * X ^ 2 * (k :
      PowerSeries ℚ) ^ 2 + 2529 * X ^ 2 * (k : PowerSeries ℚ) + 1280 * X ^ 2 + 77 * X * (k :
      PowerSeries ℚ) ^ 3 + 478 * X * (k : PowerSeries ℚ) ^ 2 + 853 * X * (k : PowerSeries ℚ) + 452
      * X - 55 * (k : PowerSeries ℚ) ^ 3 - 255 * (k : PowerSeries ℚ) ^ 2 - 380 * (k : PowerSeries
      ℚ) - 180) =
        -495 * X ^ 4 * (k : PowerSeries ℚ) ^ 3 - 2790 * X ^ 4 * (k : PowerSeries ℚ) ^ 2 - 5015 * X
        ^ 4 * (k : PowerSeries ℚ) - 2900 * X ^ 4 - 924 * X ^ 3 * (k : PowerSeries ℚ) ^ 3 - 5032 *
        X ^ 3 * (k : PowerSeries ℚ) ^ 2 - 8604 * X ^ 3 * (k : PowerSeries ℚ) - 4640 * X ^ 3 + 66 *
        X ^ 2 * (k : PowerSeries ℚ) ^ 3 + 438 * X ^ 2 * (k : PowerSeries ℚ) ^ 2 + 960 * X ^ 2 * (k
        : PowerSeries ℚ) + 696 * X ^ 2 + 572 * X * (k : PowerSeries ℚ) ^ 3 + 3070 * X * (k :
        PowerSeries ℚ) ^ 2 + 5058 * X * (k : PowerSeries ℚ) + 2560 * X + 77 * (k : PowerSeries ℚ)
        ^ 3 + 478 * (k : PowerSeries ℚ) ^ 2 + 853 * (k : PowerSeries ℚ) + 452 := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Derivation.map_natCast, derivative_X, Nat.reduceSub, pow_one,
      Nat.cast_ofNat]
    ring
  refine ⟨
      (-99 * X ^ 5 * (k : PowerSeries ℚ) ^ 3 - 558 * X ^ 5 * (k : PowerSeries ℚ) ^ 2 - 1003 * X ^
      5 * (k : PowerSeries ℚ) - 580 * X ^ 5 - 231 * X ^ 4 * (k : PowerSeries ℚ) ^ 3 - 1258 * X ^ 4
      * (k : PowerSeries ℚ) ^ 2 - 2151 * X ^ 4 * (k : PowerSeries ℚ) - 1160 * X ^ 4 + 22 * X ^ 3 *
      (k : PowerSeries ℚ) ^ 3 + 146 * X ^ 3 * (k : PowerSeries ℚ) ^ 2 + 320 * X ^ 3 * (k :
      PowerSeries ℚ) + 232 * X ^ 3 + 286 * X ^ 2 * (k : PowerSeries ℚ) ^ 3 + 1535 * X ^ 2 * (k :
      PowerSeries ℚ) ^ 2 + 2529 * X ^ 2 * (k : PowerSeries ℚ) + 1280 * X ^ 2 + 77 * X * (k :
      PowerSeries ℚ) ^ 3 + 478 * X * (k : PowerSeries ℚ) ^ 2 + 853 * X * (k : PowerSeries ℚ) + 452
      * X - 55 * (k : PowerSeries ℚ) ^ 3 - 255 * (k : PowerSeries ℚ) ^ 2 - 380 * (k : PowerSeries
      ℚ) - 180) * E ^ (k + 2), ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow, hDR, hDE]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  linear_combination (E ^ (k + 1) * (198 * E * X ^ 5 * (k : PowerSeries ℚ) ^ 4 + 1512 * E * X ^
    5 * (k : PowerSeries ℚ) ^ 3 + 4238 * E * X ^ 5 * (k : PowerSeries ℚ) ^ 2 + 5172 * E * X ^ 5 *
    (k : PowerSeries ℚ) + 2320 * E * X ^ 5 + 363 * E * X ^ 4 * (k : PowerSeries ℚ) ^ 4 + 2684 * E
    * X ^ 4 * (k : PowerSeries ℚ) ^ 3 + 7215 * E * X ^ 4 * (k : PowerSeries ℚ) ^ 2 + 8338 * E * X
    ^ 4 * (k : PowerSeries ℚ) + 3480 * E * X ^ 4 + 22 * E * X ^ 3 * (k : PowerSeries ℚ) ^ 4 + 168
    * E * X ^ 3 * (k : PowerSeries ℚ) ^ 3 + 466 * E * X ^ 3 * (k : PowerSeries ℚ) ^ 2 + 552 * E *
    X ^ 3 * (k : PowerSeries ℚ) + 232 * E * X ^ 3 - 253 * E * X ^ 2 * (k : PowerSeries ℚ) ^ 4 -
    1888 * E * X ^ 2 * (k : PowerSeries ℚ) ^ 3 - 5061 * E * X ^ 2 * (k : PowerSeries ℚ) ^ 2 - 5762
    * E * X ^ 2 * (k : PowerSeries ℚ) - 2336 * E * X ^ 2 - 165 * E * X * (k : PowerSeries ℚ) ^ 4 -
    1315 * E * X * (k : PowerSeries ℚ) ^ 3 - 3690 * E * X * (k : PowerSeries ℚ) ^ 2 - 4340 * E * X
    * (k : PowerSeries ℚ) - 1800 * E * X - 55 * E * (k : PowerSeries ℚ) ^ 4 - 475 * E * (k :
    PowerSeries ℚ) ^ 3 - 1400 * E * (k : PowerSeries ℚ) ^ 2 - 1700 * E * (k : PowerSeries ℚ) - 720
    * E - 297 * X ^ 3 * (k : PowerSeries ℚ) ^ 4 - 1971 * X ^ 3 * (k : PowerSeries ℚ) ^ 3 - 4683 *
    X ^ 3 * (k : PowerSeries ℚ) ^ 2 - 4749 * X ^ 3 * (k : PowerSeries ℚ) - 1740 * X ^ 3 - 297 * X
    ^ 2 * (k : PowerSeries ℚ) ^ 4 - 1971 * X ^ 2 * (k : PowerSeries ℚ) ^ 3 - 4683 * X ^ 2 * (k :
    PowerSeries ℚ) ^ 2 - 4749 * X ^ 2 * (k : PowerSeries ℚ) - 1740 * X ^ 2)) * hE

end A055830Diagonal

open PowerSeries OMA.S_oeis_a055837 A055830Diagonal in
theorem OMA.solution : type_of% @OMA.S_oeis_a055837.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hE : (1 - X - X ^ 2 : PowerSeries ℚ)⁻¹ * (1 - X - X ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  generalize (1 - X - X ^ 2 : PowerSeries ℚ)⁻¹ = E at hE
  have ha : ∀ j : ℕ, ((a j : ℤ) : ℚ) = coeff (j + 2) ((1 + X) * E ^ (j + 1)) := by
    intro j
    have h := col _ (hC E hE) (2 * j + 3) j
    have h0 : coeff (2 * j + 3) ((if j = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
      split_ifs <;> simp [coeff_one]
    rw [map_add, h0, zero_add, mul_assoc, coeff_X_pow_mul', if_pos (by omega)] at h
    have e : 2 * j + 3 - (j + 1) = j + 2 := by omega
    rw [e] at h
    show (((T (2 * j + 3) j : ℕ) : ℤ) : ℚ) = _
    rw [h]
    push_cast
    rfl
  obtain ⟨G, hG⟩ := key E hE k
  have h := congrArg (coeff (k + 4)) hG
  rw [map_sub, coeff_theta, cnat, sub_self, map_add, map_add,
    cn, cn, cn, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul] at h
  have h2 : ((a (k + 2) : ℤ) : ℚ) = coeff (k + 4) ((1 + X) * E ^ (k + 3)) := ha (k + 2)
  have h1 : ((a (k + 1) : ℤ) : ℚ) = coeff (k + 3) ((1 + X) * E ^ (k + 2)) := ha (k + 1)
  have h0 : ((a k : ℤ) : ℚ) = coeff (k + 2) ((1 + X) * E ^ (k + 1)) := ha k
  rw [← h2, ← h1, ← h0] at h
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  rw [e1, e2]
  apply Int.cast_injective (α := ℚ)
  push_cast
  push_cast at h
  have hmu : ((k : ℚ) + 1 : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmu
  linear_combination -h
