import OMAStatements.S_oeis_a025184
import Mathlib

/-!
# Mathar's recurrence for A025184, the diagonal `T(2n, n)` of the triangle A025177

Write `d = 2k - m` for the entry `T(m, k)`. In these coordinates the triangle counts walks on the
integers with steps `+1, -1, -3` read backwards, started at `d = 0`, with one correction in row 1.

* Let `v` be the power series with `v = X (1 + v^2 + v^4)` (built by iteration, `exists_v`), and
  `A = 1 / (1 - X (2 v + 4 v^3))`. The kernel `y - X (1 + y^2 + y^4)` has the root `y = v`; dividing
  it by `y - v` leaves a cubic whose recursion generates the columns right of the diagonal
  (`H`), while the columns on the left are `A v^(-d)` (`G`, `G_rec`).
* `F d = G d - X G (d - 1)` are the column series of the triangle (`F_rec`, `tri`), so the series
  of the sequence is the even part of `F 0 = A (1 - X v) = W (1 + v^4)`, `W = 1 / (1 - v^2 - 3 v^4)`.
* Everything is a polynomial in `v` and `W`, and `X d/dX` acts on such polynomials by
  `v ↦ v (1 + v^2 + v^4) W`, `W ↦ W^3 (2 v + 12 v^3) v (1 + v^2 + v^4)`. The recurrence is the
  coefficient form of a third order differential equation, which becomes a polynomial identity in
  `v`, `W` modulo `W (1 - v^2 - 3 v^4) = 1` (`ode`); the certificates were found by computer algebra.
-/

namespace TrinomialDiagonal

open PowerSeries OMA.S_oeis_a025184

/-- Approximants of the solution of `v = X * (1 + v ^ 2 + v ^ 4)`. -/
noncomputable def approx : ℕ → PowerSeries ℚ
  | 0 => 0
  | n + 1 => X * (1 + approx n ^ 2 + approx n ^ 4)

theorem approx_step (n : ℕ) : (X : PowerSeries ℚ) ^ n ∣ approx (n + 1) - approx n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * ((approx (n + 1) + approx n) * (1 + approx (n + 1) ^ 2 + approx n ^ 2)), ?_⟩
    have ha2 : approx (n + 1 + 1) = X * (1 + approx (n + 1) ^ 2 + approx (n + 1) ^ 4) := rfl
    have ha1 : approx (n + 1) = X * (1 + approx n ^ 2 + approx n ^ 4) := rfl
    rw [ha2]
    generalize approx (n + 1) = a1 at *
    generalize approx n = a at *
    linear_combination (X * ((a1 + a) * (1 + a1 ^ 2 + a ^ 2))) * hc - ha1

theorem approx_stab (m j : ℕ) : (X : PowerSeries ℚ) ^ m ∣ approx (m + j) - approx m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := (pow_dvd_pow (X : PowerSeries ℚ) (Nat.le_add_right m j)).trans (approx_step (m + j))
    have e : approx (m + (j + 1)) - approx m =
        (approx (m + j + 1) - approx (m + j)) + (approx (m + j) - approx m) := by
      rw [← add_assoc]; ring
    rw [e]
    exact dvd_add h ih

theorem exists_v : ∃ v : PowerSeries ℚ, v = X * (1 + v ^ 2 + v ^ 4) := by
  let v : PowerSeries ℚ := PowerSeries.mk (fun n => coeff n (approx (n + 1)))
  have hv : ∀ n, (X : PowerSeries ℚ) ^ n ∣ v - approx n := by
    intro n
    rw [X_pow_dvd_iff]
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + j := ⟨n - (m + 1), by omega⟩
    have h := approx_stab (m + 1) j
    rw [X_pow_dvd_iff] at h
    have h' := h m (Nat.lt_succ_self m)
    rw [map_sub] at h' ⊢
    rw [coeff_mk]
    linear_combination -h'
  refine ⟨v, ?_⟩
  ext n
  have h1 := hv (n + 1)
  have h2 := hv (n + 2)
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  have e : v - X * (1 + v ^ 2 + v ^ 4) = X ^ (n + 1) * (X * c2 - c1 * ((v + approx (n + 1)) *
      (1 + v ^ 2 + approx (n + 1) ^ 2)) * X) := by
    have ha : approx (n + 2) = X * (1 + approx (n + 1) ^ 2 + approx (n + 1) ^ 4) := rfl
    rw [ha] at hc2
    generalize approx (n + 1) = a1 at *
    linear_combination hc2 - (X * ((v + a1) * (1 + v ^ 2 + a1 ^ 2))) * hc1
  have h3 : coeff n (v - X * (1 + v ^ 2 + v ^ 4)) = 0 := by
    rw [e, coeff_X_pow_mul']
    simp
  rw [map_sub] at h3
  linear_combination h3

section Green

variable (v A : PowerSeries ℚ)

/-- Columns to the right of the diagonal, shifted by two. -/
noncomputable def H : ℕ → PowerSeries ℚ
  | 0 => A * v ^ 2
  | 1 => A * v
  | 2 => A
  | n + 3 => v * (H n + v * H (n + 1) + (1 + v ^ 2) * H (n + 2))

/-- The Green function of the recursion `g d = [d = 0] + X * (g (d+1) + g (d-1) + g (d-3))`. -/
noncomputable def G (d : ℤ) : PowerSeries ℚ :=
  if -2 ≤ d then H v A (d + 2).toNat else A * v ^ (-d).toNat

theorem G_nonpos (n : ℕ) : G v A (-(n : ℤ)) = A * v ^ n := by
  unfold G
  split_ifs with h
  · obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    all_goals simp [H]
  · simp

theorem G_pos (n : ℕ) : G v A ((n : ℤ) - 2) = H v A n := by
  unfold G
  rw [if_pos (by omega)]
  congr 1
  omega

theorem G_rec (hv : v = X * (1 + v ^ 2 + v ^ 4)) (hA : A * (1 - X * (2 * v + 4 * v ^ 3)) = 1)
    (d : ℤ) : G v A d = (if d = 0 then 1 else 0) +
      X * (G v A (d + 1) + G v A (d - 1) + G v A (d - 3)) := by
  rcases lt_trichotomy d 0 with h | rfl | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = -((n + 1 : ℕ) : ℤ) := ⟨(-d - 1).toNat, by omega⟩
    have e1 : -((n + 1 : ℕ) : ℤ) + 1 = -((n : ℕ) : ℤ) := by push_cast; ring
    have e2 : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
    have e3 : -((n + 1 : ℕ) : ℤ) - 3 = -((n + 4 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3, G_nonpos, G_nonpos, G_nonpos, G_nonpos, if_neg (by omega)]
    linear_combination (A * v ^ n) * hv
  · have g0 : G v A 0 = A := by simpa using G_nonpos v A 0
    have g1 : G v A (0 + 1) = H v A 3 := by
      have := G_pos v A 3
      norm_num at this
      simpa using this
    have g2 : G v A (0 - 1) = A * v := by simpa using G_nonpos v A 1
    have g3 : G v A (0 - 3) = A * v ^ 3 := by simpa using G_nonpos v A 3
    have h3 : H v A 3 = v * (A * v ^ 2 + v * (A * v) + (1 + v ^ 2) * A) := rfl
    rw [g0, g1, g2, g3, h3, if_pos rfl]
    linear_combination hA
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = ((n + 3 : ℕ) : ℤ) - 2 := ⟨(d - 1).toNat, by omega⟩
    have e1 : ((n + 3 : ℕ) : ℤ) - 2 + 1 = ((n + 4 : ℕ) : ℤ) - 2 := by push_cast; ring
    have e2 : ((n + 3 : ℕ) : ℤ) - 2 - 1 = ((n + 2 : ℕ) : ℤ) - 2 := by push_cast; ring
    have e3 : ((n + 3 : ℕ) : ℤ) - 2 - 3 = ((n : ℕ) : ℤ) - 2 := by push_cast; ring
    have R1 : H v A (n + 3) = v * (H v A n + v * H v A (n + 1) + (1 + v ^ 2) * H v A (n + 2)) :=
      rfl
    have R2 : H v A (n + 4) =
        v * (H v A (n + 1) + v * H v A (n + 2) + (1 + v ^ 2) * H v A (n + 3)) := rfl
    rw [if_neg (by omega), e1, e2, e3, G_pos, G_pos, G_pos, G_pos]
    linear_combination (1 - X * v - X * v ^ 3) * R1 - X * R2 +
      (H v A n + v * H v A (n + 1) + (1 + v ^ 2) * H v A (n + 2)) * hv

/-- The columns of the triangle A025177. -/
noncomputable def F (d : ℤ) : PowerSeries ℚ := G v A d - X * G v A (d - 1)

theorem F_rec (hv : v = X * (1 + v ^ 2 + v ^ 4)) (hA : A * (1 - X * (2 * v + 4 * v ^ 3)) = 1)
    (d : ℤ) : F v A d = (if d = 0 then 1 else 0) +
      X * (F v A (d + 1) + F v A (d - 1) + F v A (d - 3) - (if d = 1 then 1 else 0)) := by
  unfold F
  have h1 := G_rec v A hv hA d
  have h2 := G_rec v A hv hA (d - 1)
  have e1 : d - 1 + 1 = d := by ring
  have e3 : d - 1 - 3 = d - 3 - 1 := by ring
  have e4 : d + 1 - 1 = d := by ring
  have i1 : (if d - 1 = 0 then (1 : PowerSeries ℚ) else 0) = if d = 1 then 1 else 0 := by
    split_ifs <;> first | rfl | omega
  rw [e1, e3, i1] at h2
  rw [e4]
  linear_combination h1 - X * h2

theorem F_zero : F v A 0 = A * (1 - X * v) := by
  have g0 : G v A 0 = A := by simpa using G_nonpos v A 0
  have g1 : G v A (0 - 1) = A * v := by simpa using G_nonpos v A 1
  unfold F
  rw [g0, g1]
  ring

theorem F_neg_two : F v A (-2) = A * v ^ 2 * (1 - X * v) := by
  have g0 : G v A (-2) = A * v ^ 2 := by simpa using G_nonpos v A 2
  have g1 : G v A (-2 - 1) = A * v ^ 3 := by simpa using G_nonpos v A 3
  unfold F
  rw [g0, g1]
  ring

end Green

section Columns

variable (F : ℤ → PowerSeries ℚ)

theorem co0
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) +
      X * (F (d + 1) + F (d - 1) + F (d - 3) - (if d = 1 then 1 else 0))) (d : ℤ) :
    coeff 0 (F d) = if d = 0 then 1 else 0 := by
  have h := congrArg (coeff 0) (hF d)
  rw [h]
  split_ifs <;> simp

theorem cs0
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) +
      X * (F (d + 1) + F (d - 1) + F (d - 3) - (if d = 1 then 1 else 0))) (d : ℤ) :
    coeff 1 (F d) = coeff 0 (F (d + 1)) + coeff 0 (F (d - 1)) + coeff 0 (F (d - 3)) -
      (if d = 1 then 1 else 0) := by
  have h := congrArg (coeff (0 + 1)) (hF d)
  have hj : coeff (0 + 1) ((if d = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have hi : coeff 0 ((if d = 1 then 1 else 0) : PowerSeries ℚ) = if d = 1 then 1 else 0 := by
    split_ifs <;> simp
  rw [map_add, coeff_succ_X_mul, map_sub, map_add, map_add, hj, hi] at h
  rw [h]
  ring

theorem cs1
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) +
      X * (F (d + 1) + F (d - 1) + F (d - 3) - (if d = 1 then 1 else 0))) (n : ℕ) (d : ℤ) :
    coeff (n + 1 + 1) (F d) =
      coeff (n + 1) (F (d + 1)) + coeff (n + 1) (F (d - 1)) + coeff (n + 1) (F (d - 3)) := by
  have h := congrArg (coeff (n + 1 + 1)) (hF d)
  have hj : coeff (n + 1 + 1) ((if d = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have hi : coeff (n + 1) ((if d = 1 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  rw [map_add, coeff_succ_X_mul, map_sub, map_add, map_add, hj, hi] at h
  rw [h]
  ring

theorem tri
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) +
      X * (F (d + 1) + F (d - 1) + F (d - 3) - (if d = 1 then 1 else 0))) (m : ℕ) :
    ∀ k : ℤ, coeff m (F (2 * k - m)) = if 0 ≤ k then ((T m k.toNat : ℤ) : ℚ) else 0 := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro k
    have hT0 : ∀ j : ℕ, T 0 j = if j = 0 then 1 else 0 := fun j => rfl
    rw [co0 F hF, hT0]
    push_cast
    split_ifs <;> first | (exfalso; omega) | (simp)
  | one =>
    intro k
    have hT1 : ∀ j : ℕ, T 1 j = if j = 0 ∨ j = 2 then 1 else 0 := fun j => rfl
    rw [cs0 F hF, co0 F hF, co0 F hF, co0 F hF, hT1]
    push_cast
    split_ifs <;> first | (exfalso; omega) | (norm_num)
  | more m _ ih =>
    intro k
    have e1 : 2 * k - ((m + 1 + 1 : ℕ) : ℤ) + 1 = 2 * k - ((m + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have e2 : 2 * k - ((m + 1 + 1 : ℕ) : ℤ) - 1 = 2 * (k - 1) - ((m + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have e3 : 2 * k - ((m + 1 + 1 : ℕ) : ℤ) - 3 = 2 * (k - 2) - ((m + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hT : ∀ j : ℕ, T (m + 1 + 1) j = T (m + 1) j +
        (if 1 ≤ j then T (m + 1) (j - 1) else 0) + (if 2 ≤ j then T (m + 1) (j - 2) else 0) :=
      fun j => rfl
    have t1 : (k - 1).toNat = k.toNat - 1 := by omega
    have t2 : (k - 2).toNat = k.toNat - 2 := by omega
    rw [cs1 F hF m, e1, e2, e3, ih, ih, ih, hT, t1, t2]
    push_cast
    split_ifs <;> first | (exfalso; omega) | (simp)

end Columns

theorem D_ofNat (n : ℕ) [n.AtLeastTwo] : d⁄dX ℚ (no_index (OfNat.ofNat n) : PowerSeries ℚ) = 0 := by
  have h := (d⁄dX ℚ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)).map_natCast (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

theorem coeff_theta (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem series_facts : ∃ v W : PowerSeries ℚ, v = X * (1 + v ^ 2 + v ^ 4) ∧
    W * (1 - v ^ 2 - 3 * v ^ 4) = 1 ∧
    ∀ (m : ℕ) (k : ℤ), coeff m (F v ((1 + v ^ 2 + v ^ 4) * W) (2 * k - m)) =
      if 0 ≤ k then ((T m k.toNat : ℤ) : ℚ) else 0 := by
  obtain ⟨v, hv⟩ := exists_v
  have hv0 : constantCoeff v = 0 := by rw [hv]; simp
  have hW : (1 - v ^ 2 - 3 * v ^ 4)⁻¹ * (1 - v ^ 2 - 3 * v ^ 4) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [hv0])
  refine ⟨v, _, hv, hW, fun m => tri _ (F_rec v _ hv ?_) m⟩
  linear_combination hW + ((1 - v ^ 2 - 3 * v ^ 4)⁻¹ * (2 * v + 4 * v ^ 3)) * hv

set_option maxHeartbeats 4000000 in
/-- The differential equation of the diagonal series, read off coefficientwise. -/
theorem ode (v W : PowerSeries ℚ) (hv : v = X * (1 + v ^ 2 + v ^ 4))
    (hW : W * (1 - v ^ 2 - 3 * v ^ 4) = 1) (k : ℕ) :
    33 * ((k : ℚ) + 4) * (3 * ((k : ℚ) + 4) - 1) * (3 * ((k : ℚ) + 4) - 2) * coeff (2 * (k + 4))
    (W * v ^ 4 + W) + 11 * (2047 * ((k : ℚ) + 4) ^ 3 - 10725 * ((k : ℚ) + 4) ^ 2 + 17192 * ((k :
    ℚ) + 4) - 8520) * coeff (2 * (k + 3)) (W * v ^ 4 + W) + 9 * (-4397 * ((k : ℚ) + 4) ^ 3 -
    10169 * ((k : ℚ) + 4) ^ 2 + 110500 * ((k : ℚ) + 4) - 145368) * coeff (2 * (k + 2)) (W * v ^
    4 + W) + -(54 * (2 * ((k : ℚ) + 4) - 5) * (5353 * ((k : ℚ) + 4) ^ 2 - 33313 * ((k : ℚ) + 4)
    + 53904)) * coeff (2 * (k + 1)) (W * v ^ 4 + W) + -(115668 * (2 * ((k : ℚ) + 4) - 5) * (2 *
    ((k : ℚ) + 4) - 7) * (((k : ℚ) + 4) - 4)) * coeff (2 * (k + 0)) (W * v ^ 4 + W) = 0 := by
  have hXP : X * (1 + v ^ 2 + v ^ 4) = v := hv.symm
  have hv0 : constantCoeff v = 0 := by rw [hv]; simp
  have hP0 : (1 + v ^ 2 + v ^ 4 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hv0] at this
  have hDv0 : d⁄dX ℚ v = (1 + v ^ 2 + v ^ 4) + X * ((2 * v + 4 * v ^ 3) * d⁄dX ℚ v) := by
    have h := congrArg (d⁄dX ℚ) hv
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
      derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
    linear_combination h
  have hDv : X * d⁄dX ℚ v = v * (1 + v ^ 2 + v ^ 4) * W := by
    linear_combination (W * v) * hDv0 + (W * d⁄dX ℚ v) * hXP - (X * d⁄dX ℚ v) * hW
  have hDW0 : d⁄dX ℚ W * (1 - v ^ 2 - 3 * v ^ 4) = W * ((2 * v + 12 * v ^ 3) * d⁄dX ℚ v) := by
    have h := congrArg (d⁄dX ℚ) hW
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul, D_ofNat, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
    linear_combination h
  have hDW : X * d⁄dX ℚ W = W ^ 3 * (2 * v + 12 * v ^ 3) * v * (1 + v ^ 2 + v ^ 4) := by
    linear_combination (X * W) * hDW0 + (W ^ 2 * (2 * v + 12 * v ^ 3)) * hDv -
      (X * d⁄dX ℚ W) * hW
  obtain ⟨B, hB⟩ : ∃ B : PowerSeries ℚ, B = W * v ^ 4 + W := ⟨_, rfl⟩
  rw [← hB]
  have k1 : ∀ m : ℕ, coeff m (X * d⁄dX ℚ (B)) = (m : ℚ) * coeff m (B) :=
    fun m => coeff_theta _ m
  have k2 : ∀ m : ℕ, coeff m (X * d⁄dX ℚ (X * d⁄dX ℚ (B))) = (m : ℚ) * coeff m (X * d⁄dX ℚ (B)) :=
    fun m => coeff_theta _ m
  have k3 : ∀ m : ℕ, coeff m (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (B)))) = (m : ℚ) * coeff m (X * d⁄dX ℚ (X * d⁄dX ℚ (B))) :=
    fun m => coeff_theta _ m
  have hd1 : d⁄dX ℚ (W * v ^ 4 + W) =
      (4 * W * v ^ 3) * d⁄dX ℚ v + (v ^ 4 + 1) * d⁄dX ℚ W := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have hb1 : X * d⁄dX ℚ (B) =
      12 * W ^ 3 * v ^ 12 + 14 * W ^ 3 * v ^ 10 + 26 * W ^ 3 * v ^ 8 + 16 * W ^ 3 * v ^ 6 + 14 *
      W ^ 3 * v ^ 4 + 2 * W ^ 3 * v ^ 2 + 4 * W ^ 2 * v ^ 8 + 4 * W ^ 2 * v ^ 6 + 4 * W ^ 2 * v
      ^ 4 := by
    rw [hB, hd1]
    linear_combination (4 * W * v ^ 3) * hDv + (v ^ 4 + 1) * hDW
  have hd2 : d⁄dX ℚ (12 * W ^ 3 * v ^ 12 + 14 * W ^ 3 * v ^ 10 + 26 * W ^ 3 * v ^ 8 + 16 * W ^ 3 * v ^ 6 + 14 * W ^ 3 * v ^ 4 + 2 * W ^ 3 * v ^ 2 + 4 * W ^ 2 * v ^ 8 + 4 * W ^ 2 * v ^ 6 + 4 * W ^ 2 * v ^ 4) =
      (144 * W ^ 3 * v ^ 11 + 140 * W ^ 3 * v ^ 9 + 208 * W ^ 3 * v ^ 7 + 96 * W ^ 3 * v ^ 5 +
      56 * W ^ 3 * v ^ 3 + 4 * W ^ 3 * v + 32 * W ^ 2 * v ^ 7 + 24 * W ^ 2 * v ^ 5 + 16 * W ^ 2
      * v ^ 3) * d⁄dX ℚ v + (36 * W ^ 2 * v ^ 12 + 42 * W ^ 2 * v ^ 10 + 78 * W ^ 2 * v ^ 8 + 48
      * W ^ 2 * v ^ 6 + 42 * W ^ 2 * v ^ 4 + 6 * W ^ 2 * v ^ 2 + 8 * W * v ^ 8 + 8 * W * v ^ 6 +
      8 * W * v ^ 4) * d⁄dX ℚ W := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have hb2 : X * d⁄dX ℚ (X * d⁄dX ℚ (B)) =
      432 * W ^ 5 * v ^ 20 + 1008 * W ^ 5 * v ^ 18 + 2028 * W ^ 5 * v ^ 16 + 2328 * W ^ 5 * v ^
      14 + 2352 * W ^ 5 * v ^ 12 + 1488 * W ^ 5 * v ^ 10 + 768 * W ^ 5 * v ^ 8 + 168 * W ^ 5 * v
      ^ 6 + 12 * W ^ 5 * v ^ 4 + 240 * W ^ 4 * v ^ 16 + 492 * W ^ 4 * v ^ 14 + 812 * W ^ 4 * v ^
      12 + 684 * W ^ 4 * v ^ 10 + 488 * W ^ 4 * v ^ 8 + 172 * W ^ 4 * v ^ 6 + 60 * W ^ 4 * v ^ 4
      + 4 * W ^ 4 * v ^ 2 + 32 * W ^ 3 * v ^ 12 + 56 * W ^ 3 * v ^ 10 + 72 * W ^ 3 * v ^ 8 + 40
      * W ^ 3 * v ^ 6 + 16 * W ^ 3 * v ^ 4 := by
    rw [hb1, hd2]
    linear_combination (144 * W ^ 3 * v ^ 11 + 140 * W ^ 3 * v ^ 9 + 208 * W ^ 3 * v ^ 7 + 96 *
    W ^ 3 * v ^ 5 + 56 * W ^ 3 * v ^ 3 + 4 * W ^ 3 * v + 32 * W ^ 2 * v ^ 7 + 24 * W ^ 2 * v ^ 5
    + 16 * W ^ 2 * v ^ 3) * hDv + (36 * W ^ 2 * v ^ 12 + 42 * W ^ 2 * v ^ 10 + 78 * W ^ 2 * v ^
    8 + 48 * W ^ 2 * v ^ 6 + 42 * W ^ 2 * v ^ 4 + 6 * W ^ 2 * v ^ 2 + 8 * W * v ^ 8 + 8 * W * v
    ^ 6 + 8 * W * v ^ 4) * hDW
  have hd3 : d⁄dX ℚ (432 * W ^ 5 * v ^ 20 + 1008 * W ^ 5 * v ^ 18 + 2028 * W ^ 5 * v ^ 16 + 2328 * W ^ 5 * v ^ 14 + 2352 * W ^ 5 * v ^ 12 + 1488 * W ^ 5 * v ^ 10 + 768 * W ^ 5 * v ^ 8 + 168 * W ^ 5 * v ^ 6 + 12 * W ^ 5 * v ^ 4 + 240 * W ^ 4 * v ^ 16 + 492 * W ^ 4 * v ^ 14 + 812 * W ^ 4 * v ^ 12 + 684 * W ^ 4 * v ^ 10 + 488 * W ^ 4 * v ^ 8 + 172 * W ^ 4 * v ^ 6 + 60 * W ^ 4 * v ^ 4 + 4 * W ^ 4 * v ^ 2 + 32 * W ^ 3 * v ^ 12 + 56 * W ^ 3 * v ^ 10 + 72 * W ^ 3 * v ^ 8 + 40 * W ^ 3 * v ^ 6 + 16 * W ^ 3 * v ^ 4) =
      (8640 * W ^ 5 * v ^ 19 + 18144 * W ^ 5 * v ^ 17 + 32448 * W ^ 5 * v ^ 15 + 32592 * W ^ 5 *
      v ^ 13 + 28224 * W ^ 5 * v ^ 11 + 14880 * W ^ 5 * v ^ 9 + 6144 * W ^ 5 * v ^ 7 + 1008 * W
      ^ 5 * v ^ 5 + 48 * W ^ 5 * v ^ 3 + 3840 * W ^ 4 * v ^ 15 + 6888 * W ^ 4 * v ^ 13 + 9744 *
      W ^ 4 * v ^ 11 + 6840 * W ^ 4 * v ^ 9 + 3904 * W ^ 4 * v ^ 7 + 1032 * W ^ 4 * v ^ 5 + 240
      * W ^ 4 * v ^ 3 + 8 * W ^ 4 * v + 384 * W ^ 3 * v ^ 11 + 560 * W ^ 3 * v ^ 9 + 576 * W ^ 3
      * v ^ 7 + 240 * W ^ 3 * v ^ 5 + 64 * W ^ 3 * v ^ 3) * d⁄dX ℚ v + (2160 * W ^ 4 * v ^ 20 +
      5040 * W ^ 4 * v ^ 18 + 10140 * W ^ 4 * v ^ 16 + 11640 * W ^ 4 * v ^ 14 + 11760 * W ^ 4 *
      v ^ 12 + 7440 * W ^ 4 * v ^ 10 + 3840 * W ^ 4 * v ^ 8 + 840 * W ^ 4 * v ^ 6 + 60 * W ^ 4 *
      v ^ 4 + 960 * W ^ 3 * v ^ 16 + 1968 * W ^ 3 * v ^ 14 + 3248 * W ^ 3 * v ^ 12 + 2736 * W ^
      3 * v ^ 10 + 1952 * W ^ 3 * v ^ 8 + 688 * W ^ 3 * v ^ 6 + 240 * W ^ 3 * v ^ 4 + 16 * W ^ 3
      * v ^ 2 + 96 * W ^ 2 * v ^ 12 + 168 * W ^ 2 * v ^ 10 + 216 * W ^ 2 * v ^ 8 + 120 * W ^ 2 *
      v ^ 6 + 48 * W ^ 2 * v ^ 4) * d⁄dX ℚ W := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, smul_eq_mul,
      nsmul_eq_mul, D_ofNat, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have hb3 : X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (B))) =
      25920 * W ^ 7 * v ^ 28 + 90720 * W ^ 7 * v ^ 26 + 222480 * W ^ 7 * v ^ 24 + 356520 * W ^ 7
      * v ^ 22 + 456120 * W ^ 7 * v ^ 20 + 437160 * W ^ 7 * v ^ 18 + 338160 * W ^ 7 * v ^ 16 +
      191520 * W ^ 7 * v ^ 14 + 81120 * W ^ 7 * v ^ 12 + 20280 * W ^ 7 * v ^ 10 + 2520 * W ^ 7 *
      v ^ 8 + 120 * W ^ 7 * v ^ 6 + 20160 * W ^ 6 * v ^ 24 + 63840 * W ^ 6 * v ^ 22 + 139200 * W
      ^ 6 * v ^ 20 + 190960 * W ^ 6 * v ^ 18 + 204400 * W ^ 6 * v ^ 16 + 156080 * W ^ 6 * v ^ 14
      + 94560 * W ^ 6 * v ^ 12 + 39120 * W ^ 6 * v ^ 10 + 12160 * W ^ 6 * v ^ 8 + 1760 * W ^ 6 *
      v ^ 6 + 80 * W ^ 6 * v ^ 4 + 4992 * W ^ 5 * v ^ 20 + 14088 * W ^ 5 * v ^ 18 + 26760 * W ^
      5 * v ^ 16 + 30480 * W ^ 5 * v ^ 14 + 26104 * W ^ 5 * v ^ 12 + 14560 * W ^ 5 * v ^ 10 +
      6088 * W ^ 5 * v ^ 8 + 1376 * W ^ 5 * v ^ 6 + 248 * W ^ 5 * v ^ 4 + 8 * W ^ 5 * v ^ 2 +
      384 * W ^ 4 * v ^ 16 + 944 * W ^ 4 * v ^ 14 + 1520 * W ^ 4 * v ^ 12 + 1376 * W ^ 4 * v ^
      10 + 880 * W ^ 4 * v ^ 8 + 304 * W ^ 4 * v ^ 6 + 64 * W ^ 4 * v ^ 4 := by
    rw [hb2, hd3]
    linear_combination (8640 * W ^ 5 * v ^ 19 + 18144 * W ^ 5 * v ^ 17 + 32448 * W ^ 5 * v ^ 15
    + 32592 * W ^ 5 * v ^ 13 + 28224 * W ^ 5 * v ^ 11 + 14880 * W ^ 5 * v ^ 9 + 6144 * W ^ 5 * v
    ^ 7 + 1008 * W ^ 5 * v ^ 5 + 48 * W ^ 5 * v ^ 3 + 3840 * W ^ 4 * v ^ 15 + 6888 * W ^ 4 * v ^
    13 + 9744 * W ^ 4 * v ^ 11 + 6840 * W ^ 4 * v ^ 9 + 3904 * W ^ 4 * v ^ 7 + 1032 * W ^ 4 * v
    ^ 5 + 240 * W ^ 4 * v ^ 3 + 8 * W ^ 4 * v + 384 * W ^ 3 * v ^ 11 + 560 * W ^ 3 * v ^ 9 + 576
    * W ^ 3 * v ^ 7 + 240 * W ^ 3 * v ^ 5 + 64 * W ^ 3 * v ^ 3) * hDv + (2160 * W ^ 4 * v ^ 20 +
    5040 * W ^ 4 * v ^ 18 + 10140 * W ^ 4 * v ^ 16 + 11640 * W ^ 4 * v ^ 14 + 11760 * W ^ 4 * v
    ^ 12 + 7440 * W ^ 4 * v ^ 10 + 3840 * W ^ 4 * v ^ 8 + 840 * W ^ 4 * v ^ 6 + 60 * W ^ 4 * v ^
    4 + 960 * W ^ 3 * v ^ 16 + 1968 * W ^ 3 * v ^ 14 + 3248 * W ^ 3 * v ^ 12 + 2736 * W ^ 3 * v
    ^ 10 + 1952 * W ^ 3 * v ^ 8 + 688 * W ^ 3 * v ^ 6 + 240 * W ^ 3 * v ^ 4 + 16 * W ^ 3 * v ^ 2
    + 96 * W ^ 2 * v ^ 12 + 168 * W ^ 2 * v ^ 10 + 216 * W ^ 2 * v ^ 8 + 120 * W ^ 2 * v ^ 6 +
    48 * W ^ 2 * v ^ 4) * hDW
  generalize X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (B))) = B3 at *
  generalize X * d⁄dX ℚ (X * d⁄dX ℚ (B)) = B2 at *
  generalize X * d⁄dX ℚ (B) = B1 at *
  have hX1 : X ^ 2 * (1 + v ^ 2 + v ^ 4) ^ 8 = v ^ 2 * (1 + v ^ 2 + v ^ 4) ^ 6 := by
    have e : (X * (1 + v ^ 2 + v ^ 4)) ^ 2 = v ^ 2 := by rw [hXP]
    linear_combination ((1 + v ^ 2 + v ^ 4) ^ 6) * e
  have hX2 : X ^ 4 * (1 + v ^ 2 + v ^ 4) ^ 8 = v ^ 4 * (1 + v ^ 2 + v ^ 4) ^ 4 := by
    have e : (X * (1 + v ^ 2 + v ^ 4)) ^ 4 = v ^ 4 := by rw [hXP]
    linear_combination ((1 + v ^ 2 + v ^ 4) ^ 4) * e
  have hX3 : X ^ 6 * (1 + v ^ 2 + v ^ 4) ^ 8 = v ^ 6 * (1 + v ^ 2 + v ^ 4) ^ 2 := by
    have e : (X * (1 + v ^ 2 + v ^ 4)) ^ 6 = v ^ 6 := by rw [hXP]
    linear_combination ((1 + v ^ 2 + v ^ 4) ^ 2) * e
  have hX4 : X ^ 8 * (1 + v ^ 2 + v ^ 4) ^ 8 = v ^ 8 * (1 + v ^ 2 + v ^ 4) ^ 0 := by
    have e : (X * (1 + v ^ 2 + v ^ 4)) ^ 8 = v ^ 8 := by rw [hXP]
    linear_combination ((1 + v ^ 2 + v ^ 4) ^ 0) * e
  have hode' :
      (264 * B1 + (-594) * B2 + 297 * B3) + X ^ 2 * ((-528) * B + 82852 * B1 + (-100848) * B2 +
      22517 * B3) + X ^ 4 * ((-15840) * B + 614160 * B1 + (-657918) * B2 + (-39573) * B3) + X ^
      6 * ((-925344) * B + (-667224) * B1 + (-320004) * B2 + (-578124) * B3) + X ^ 8 *
      ((-1388016) * B1 + (-1850688) * B2 + (-462672) * B3) =
        0 := by
    apply mul_left_cancel₀ (pow_ne_zero 8 hP0)
    linear_combination ((1 + v ^ 2 + v ^ 4) ^ 8 * ((-528) * X ^ 2 + (-15840) * X ^ 4 + (-925344)
    * X ^ 6)) * hB + ((1 + v ^ 2 + v ^ 4) ^ 8 * ((264) * X ^ 0 + (82852) * X ^ 2 + (614160) * X
    ^ 4 + (-667224) * X ^ 6 + (-1388016) * X ^ 8)) * hb1 + ((1 + v ^ 2 + v ^ 4) ^ 8 * ((-594) *
    X ^ 0 + (-100848) * X ^ 2 + (-657918) * X ^ 4 + (-320004) * X ^ 6 + (-1850688) * X ^ 8)) *
    hb2 + ((1 + v ^ 2 + v ^ 4) ^ 8 * ((297) * X ^ 0 + (22517) * X ^ 2 + (-39573) * X ^ 4 +
    (-578124) * X ^ 6 + (-462672) * X ^ 8)) * hb3 + (583640640 * W ^ 7 * v ^ 28 + 2042742240 * W
    ^ 7 * v ^ 26 + 5009582160 * W ^ 7 * v ^ 24 + 8027760840 * W ^ 7 * v ^ 22 + 10270454040 * W ^
    7 * v ^ 20 + 9843531720 * W ^ 7 * v ^ 18 + 7614348720 * W ^ 7 * v ^ 16 + 4312455840 * W ^ 7
    * v ^ 14 + 1826579040 * W ^ 7 * v ^ 12 + 456644760 * W ^ 7 * v ^ 10 + 56742840 * W ^ 7 * v ^
    8 + 2702040 * W ^ 7 * v ^ 6 + 453942720 * W ^ 6 * v ^ 24 + 1437485280 * W ^ 6 * v ^ 22 +
    3134366400 * W ^ 6 * v ^ 20 + 4299846320 * W ^ 6 * v ^ 18 + 4602474800 * W ^ 6 * v ^ 16 +
    3514453360 * W ^ 6 * v ^ 14 + 2129207520 * W ^ 6 * v ^ 12 + 880865040 * W ^ 6 * v ^ 10 +
    273806720 * W ^ 6 * v ^ 8 + 39629920 * W ^ 6 * v ^ 6 + 1801360 * W ^ 6 * v ^ 4 + 68838528 *
    W ^ 5 * v ^ 20 + 215564712 * W ^ 5 * v ^ 18 + 398035176 * W ^ 5 * v ^ 16 + 451544016 * W ^ 5
    * v ^ 14 + 350589272 * W ^ 5 * v ^ 12 + 177785696 * W ^ 5 * v ^ 10 + 59632232 * W ^ 5 * v ^
    8 + 14040928 * W ^ 5 * v ^ 6 + 4374040 * W ^ 5 * v ^ 4 + 180136 * W ^ 5 * v ^ 2 - 15556992 *
    W ^ 4 * v ^ 16 - 28361168 * W ^ 4 * v ^ 14 - 47662736 * W ^ 4 * v ^ 12 - 37996640 * W ^ 4 *
    v ^ 10 - 29398864 * W ^ 4 * v ^ 8 - 10500688 * W ^ 4 * v ^ 6 - 4609792 * W ^ 4 * v ^ 4 -
    403392 * W ^ 4 * v ^ 2 - 2232912 * W ^ 3 * v ^ 12 - 4487560 * W ^ 3 * v ^ 10 - 5106904 * W ^
    3 * v ^ 8 - 2708288 * W ^ 3 * v ^ 6 - 453640 * W ^ 3 * v ^ 4 + 165704 * W ^ 3 * v ^ 2 +
    331408 * W ^ 2 * v ^ 8 + 331408 * W ^ 2 * v ^ 6 + 331408 * W ^ 2 * v ^ 4 - 528 * W * v ^ 4 -
    528 * W) * hX1 + (-1025732160 * W ^ 7 * v ^ 28 - 3590062560 * W ^ 7 * v ^ 26 - 8804201040 *
    W ^ 7 * v ^ 24 - 14108565960 * W ^ 7 * v ^ 22 - 18050036760 * W ^ 7 * v ^ 20 - 17299732680 *
    W ^ 7 * v ^ 18 - 13382005680 * W ^ 7 * v ^ 16 - 7579020960 * W ^ 7 * v ^ 14 - 3210161760 * W
    ^ 7 * v ^ 12 - 802540440 * W ^ 7 * v ^ 10 - 99723960 * W ^ 7 * v ^ 8 - 4748760 * W ^ 7 * v ^
    6 - 797791680 * W ^ 6 * v ^ 24 - 2526340320 * W ^ 6 * v ^ 22 - 5508561600 * W ^ 6 * v ^ 20 -
    7556860080 * W ^ 6 * v ^ 18 - 8088721200 * W ^ 6 * v ^ 16 - 6176553840 * W ^ 6 * v ^ 14 -
    3742022880 * W ^ 6 * v ^ 12 - 1548095760 * W ^ 6 * v ^ 10 - 481207680 * W ^ 6 * v ^ 8 -
    69648480 * W ^ 6 * v ^ 6 - 3165840 * W ^ 6 * v ^ 4 - 481768992 * W ^ 5 * v ^ 20 - 1220685768
    * W ^ 5 * v ^ 18 - 2393231184 * W ^ 5 * v ^ 16 - 2737818144 * W ^ 5 * v ^ 14 - 2580436728 *
    W ^ 5 * v ^ 12 - 1555164864 * W ^ 5 * v ^ 10 - 746201448 * W ^ 5 * v ^ 8 - 164982672 * W ^ 5
    * v ^ 6 - 17709120 * W ^ 5 * v ^ 4 - 316584 * W ^ 5 * v ^ 2 - 173096352 * W ^ 4 * v ^ 16 -
    361052568 * W ^ 4 * v ^ 14 - 594380376 * W ^ 4 * v ^ 12 - 504468360 * W ^ 4 * v ^ 10 -
    355888224 * W ^ 4 * v ^ 8 - 125192088 * W ^ 4 * v ^ 6 - 42007752 * W ^ 4 * v ^ 4 - 2631672 *
    W ^ 4 * v ^ 2 - 13683456 * W ^ 3 * v ^ 12 - 28245168 * W ^ 3 * v ^ 10 - 31401936 * W ^ 3 * v
    ^ 8 - 16490160 * W ^ 3 * v ^ 6 - 1928448 * W ^ 3 * v ^ 4 + 1228320 * W ^ 3 * v ^ 2 + 2456640
    * W ^ 2 * v ^ 8 + 2456640 * W ^ 2 * v ^ 6 + 2456640 * W ^ 2 * v ^ 4 - 15840 * W * v ^ 4 -
    15840 * W) * hX2 + (-14984974080 * W ^ 7 * v ^ 28 - 52447409280 * W ^ 7 * v ^ 26 -
    128621027520 * W ^ 7 * v ^ 24 - 206112768480 * W ^ 7 * v ^ 22 - 263693918880 * W ^ 7 * v ^
    20 - 252732687840 * W ^ 7 * v ^ 18 - 195498411840 * W ^ 7 * v ^ 16 - 110722308480 * W ^ 7 *
    v ^ 14 - 46897418880 * W ^ 7 * v ^ 12 - 11724354720 * W ^ 7 * v ^ 10 - 1456872480 * W ^ 7 *
    v ^ 8 - 69374880 * W ^ 7 * v ^ 6 - 11654979840 * W ^ 6 * v ^ 24 - 36907436160 * W ^ 6 * v ^
    22 - 80474860800 * W ^ 6 * v ^ 20 - 110398559040 * W ^ 6 * v ^ 18 - 118168545600 * W ^ 6 * v
    ^ 16 - 90233593920 * W ^ 6 * v ^ 14 - 54667405440 * W ^ 6 * v ^ 12 - 22616210880 * W ^ 6 * v
    ^ 10 - 7029987840 * W ^ 6 * v ^ 8 - 1017498240 * W ^ 6 * v ^ 6 - 46249920 * W ^ 6 * v ^ 4 -
    3024236736 * W ^ 5 * v ^ 20 - 8467174944 * W ^ 5 * v ^ 18 - 16119566352 * W ^ 5 * v ^ 16 -
    18366188832 * W ^ 5 * v ^ 14 - 15843998304 * W ^ 5 * v ^ 12 - 8893651392 * W ^ 5 * v ^ 10 -
    3765381984 * W ^ 5 * v ^ 8 - 849259296 * W ^ 5 * v ^ 6 - 147214800 * W ^ 5 * v ^ 4 - 4624992
    * W ^ 5 * v ^ 2 - 298800576 * W ^ 4 * v ^ 16 - 703191024 * W ^ 4 * v ^ 14 - 1138591728 * W ^
    4 * v ^ 12 - 1014381360 * W ^ 4 * v ^ 10 - 664911072 * W ^ 4 * v ^ 8 - 230790384 * W ^ 4 * v
    ^ 6 - 56200176 * W ^ 4 * v ^ 4 - 1280016 * W ^ 4 * v ^ 2 - 18246816 * W ^ 3 * v ^ 12 -
    27261360 * W ^ 3 * v ^ 10 - 40388112 * W ^ 3 * v ^ 8 - 23475744 * W ^ 3 * v ^ 6 - 14461200 *
    W ^ 3 * v ^ 4 - 1334448 * W ^ 3 * v ^ 2 - 2668896 * W ^ 2 * v ^ 8 - 2668896 * W ^ 2 * v ^ 6
    - 2668896 * W ^ 2 * v ^ 4 - 925344 * W * v ^ 4 - 925344 * W) * hX3 + (-11992458240 * W ^ 7 *
    v ^ 28 - 41973603840 * W ^ 7 * v ^ 26 - 102935266560 * W ^ 7 * v ^ 24 - 164951821440 * W ^ 7
    * v ^ 22 - 211033952640 * W ^ 7 * v ^ 20 - 202261691520 * W ^ 7 * v ^ 18 - 156457163520 * W
    ^ 7 * v ^ 16 - 88610941440 * W ^ 7 * v ^ 14 - 37531952640 * W ^ 7 * v ^ 12 - 9382988160 * W
    ^ 7 * v ^ 10 - 1165933440 * W ^ 7 * v ^ 8 - 55520640 * W ^ 7 * v ^ 6 - 9327467520 * W ^ 6 *
    v ^ 24 - 29536980480 * W ^ 6 * v ^ 22 - 64403942400 * W ^ 6 * v ^ 20 - 88351845120 * W ^ 6 *
    v ^ 18 - 94570156800 * W ^ 6 * v ^ 16 - 72213845760 * W ^ 6 * v ^ 14 - 43750264320 * W ^ 6 *
    v ^ 12 - 18099728640 * W ^ 6 * v ^ 10 - 5626091520 * W ^ 6 * v ^ 8 - 814302720 * W ^ 6 * v ^
    6 - 37013760 * W ^ 6 * v ^ 4 - 3109155840 * W ^ 5 * v ^ 20 - 8383616640 * W ^ 5 * v ^ 18 -
    16134297984 * W ^ 5 * v ^ 16 - 18410644224 * W ^ 5 * v ^ 14 - 16430408064 * W ^ 5 * v ^ 12 -
    9490328064 * W ^ 5 * v ^ 10 - 4238075520 * W ^ 5 * v ^ 8 - 947552256 * W ^ 5 * v ^ 6 -
    136950912 * W ^ 5 * v ^ 4 - 3701376 * W ^ 5 * v ^ 2 - 621831168 * W ^ 4 * v ^ 16 -
    1347300864 * W ^ 4 * v ^ 14 - 2206020096 * W ^ 4 * v ^ 12 - 1902507264 * W ^ 4 * v ^ 10 -
    1310287104 * W ^ 4 * v ^ 8 - 458970624 * W ^ 4 * v ^ 6 - 140652288 * W ^ 4 * v ^ 4 - 7402752
    * W ^ 4 * v ^ 2 - 75878208 * W ^ 3 * v ^ 12 - 123070752 * W ^ 3 * v ^ 10 - 169337952 * W ^ 3
    * v ^ 8 - 96235776 * W ^ 3 * v ^ 6 - 49043232 * W ^ 3 * v ^ 4 - 2776032 * W ^ 3 * v ^ 2 -
    5552064 * W ^ 2 * v ^ 8 - 5552064 * W ^ 2 * v ^ 6 - 5552064 * W ^ 2 * v ^ 4) * hX4 +
    (-2566080 * W ^ 6 * v ^ 56 - 28654560 * W ^ 6 * v ^ 54 - 177558480 * W ^ 6 * v ^ 52 -
    967138920 * W ^ 6 * v ^ 50 - 4393920960 * W ^ 6 * v ^ 48 - 16522915200 * W ^ 6 * v ^ 46 -
    50692289640 * W ^ 6 * v ^ 44 - 129187083360 * W ^ 6 * v ^ 42 - 277245270840 * W ^ 6 * v ^ 40
    - 504569247600 * W ^ 6 * v ^ 38 - 785364447360 * W ^ 6 * v ^ 36 - 1044663897000 * W ^ 6 * v
    ^ 34 - 1188164164080 * W ^ 6 * v ^ 32 - 1144814513160 * W ^ 6 * v ^ 30 - 923216156280 * W ^
    6 * v ^ 28 - 604520510760 * W ^ 6 * v ^ 26 - 302787924360 * W ^ 6 * v ^ 24 - 96502370640 * W
    ^ 6 * v ^ 22 + 16880160 * W ^ 6 * v ^ 20 + 21490221360 * W ^ 6 * v ^ 18 + 14022159600 * W ^
    6 * v ^ 16 + 4674635040 * W ^ 6 * v ^ 14 + 865656120 * W ^ 6 * v ^ 12 + 85378200 * W ^ 6 * v
    ^ 10 + 3771240 * W ^ 6 * v ^ 8 + 35640 * W ^ 6 * v ^ 6 - 1140480 * W ^ 5 * v ^ 52 - 12355200
    * W ^ 5 * v ^ 50 - 73267920 * W ^ 5 * v ^ 48 - 388841640 * W ^ 5 * v ^ 46 - 1723551720 * W ^
    5 * v ^ 44 - 6233250320 * W ^ 5 * v ^ 42 - 18058145440 * W ^ 5 * v ^ 40 - 42599420240 * W ^
    5 * v ^ 38 - 82890937320 * W ^ 5 * v ^ 36 - 132669477160 * W ^ 5 * v ^ 34 - 174083432960 * W
    ^ 5 * v ^ 32 - 181982393760 * W ^ 5 * v ^ 30 - 142144058080 * W ^ 5 * v ^ 28 - 64693206200 *
    W ^ 5 * v ^ 26 + 17510644240 * W ^ 5 * v ^ 24 + 69384358480 * W ^ 5 * v ^ 22 + 79266154280 *
    W ^ 5 * v ^ 20 + 58787293560 * W ^ 5 * v ^ 18 + 31874052400 * W ^ 5 * v ^ 16 + 12418525640 *
    W ^ 5 * v ^ 14 + 3514388520 * W ^ 5 * v ^ 12 + 638278720 * W ^ 5 * v ^ 10 + 62336960 * W ^ 5
    * v ^ 8 + 2573560 * W ^ 5 * v ^ 6 + 23760 * W ^ 5 * v ^ 4 - 28512 * W ^ 4 * v ^ 48 - 336600
    * W ^ 4 * v ^ 46 - 1995576 * W ^ 4 * v ^ 44 - 2113320 * W ^ 4 * v ^ 42 + 18975176 * W ^ 4 *
    v ^ 40 + 139294056 * W ^ 4 * v ^ 38 + 644156592 * W ^ 4 * v ^ 36 + 2169318928 * W ^ 4 * v ^
    34 + 5813400600 * W ^ 4 * v ^ 32 + 12719603952 * W ^ 4 * v ^ 30 + 23124154936 * W ^ 4 * v ^
    28 + 35099716680 * W ^ 4 * v ^ 26 + 44870497848 * W ^ 4 * v ^ 24 + 47758734648 * W ^ 4 * v ^
    22 + 42368282016 * W ^ 4 * v ^ 20 + 30522818712 * W ^ 4 * v ^ 18 + 17823013952 * W ^ 4 * v ^
    16 + 8019590760 * W ^ 4 * v ^ 14 + 2773519704 * W ^ 4 * v ^ 12 + 643239536 * W ^ 4 * v ^ 10
    + 99101472 * W ^ 4 * v ^ 8 + 8937408 * W ^ 4 * v ^ 6 + 291808 * W ^ 4 * v ^ 4 + 2376 * W ^ 4
    * v ^ 2 + 19008 * W ^ 3 * v ^ 44 + 185856 * W ^ 3 * v ^ 42 + 993696 * W ^ 3 * v ^ 40 +
    6909408 * W ^ 3 * v ^ 38 + 35616152 * W ^ 3 * v ^ 36 + 132556600 * W ^ 3 * v ^ 34 +
    388945208 * W ^ 3 * v ^ 32 + 920396128 * W ^ 3 * v ^ 30 + 1793844312 * W ^ 3 * v ^ 28 +
    2900144728 * W ^ 3 * v ^ 26 + 3885211824 * W ^ 3 * v ^ 24 + 4313732120 * W ^ 3 * v ^ 22 +
    3990214992 * W ^ 3 * v ^ 20 + 3015899992 * W ^ 3 * v ^ 18 + 1860906944 * W ^ 3 * v ^ 16 +
    857357128 * W ^ 3 * v ^ 14 + 283506776 * W ^ 3 * v ^ 12 + 37828176 * W ^ 3 * v ^ 10 -
    3875848 * W ^ 3 * v ^ 8 - 1102104 * W ^ 3 * v ^ 6 - 147224 * W ^ 3 * v ^ 4 - 1056 * W ^ 2 *
    v ^ 40 - 9504 * W ^ 2 * v ^ 38 - 47520 * W ^ 2 * v ^ 36 - 497728 * W ^ 2 * v ^ 34 - 2767072
    * W ^ 2 * v ^ 32 - 10248304 * W ^ 2 * v ^ 30 - 29760752 * W ^ 2 * v ^ 28 - 68472608 * W ^ 2
    * v ^ 26 - 128951984 * W ^ 2 * v ^ 24 - 196895280 * W ^ 2 * v ^ 22 - 244281504 * W ^ 2 * v ^
    20 - 244090608 * W ^ 2 * v ^ 18 - 190758128 * W ^ 2 * v ^ 16 - 118575632 * W ^ 2 * v ^ 14 -
    55233056 * W ^ 2 * v ^ 12 - 20037136 * W ^ 2 * v ^ 10 - 3826864 * W ^ 2 * v ^ 8 + 638816 * W
    ^ 2 * v ^ 6 + 17424 * W ^ 2 * v ^ 4 + 528 * W ^ 2 * v ^ 2 + 528 * W * v ^ 30 + 3168 * W * v
    ^ 28 + 11616 * W * v ^ 26 + 45408 * W * v ^ 24 + 121968 * W * v ^ 22 + 267168 * W * v ^ 20 +
    1364112 * W * v ^ 18 + 2443104 * W * v ^ 16 + 4330224 * W * v ^ 14 + 4253664 * W * v ^ 12 +
    4076784 * W * v ^ 10 + 2054496 * W * v ^ 8 + 1000320 * W * v ^ 6 + 19008 * W * v ^ 4 + 528 *
    W * v ^ 2) * hW
  have hode :
      (((264 : ℤ) : PowerSeries ℚ) * B1 + ((-594 : ℤ) : PowerSeries ℚ) * B2 + ((297 : ℤ) :
      PowerSeries ℚ) * B3) + X ^ 2 * (((-528 : ℤ) : PowerSeries ℚ) * B + ((82852 : ℤ) :
      PowerSeries ℚ) * B1 + ((-100848 : ℤ) : PowerSeries ℚ) * B2 + ((22517 : ℤ) : PowerSeries ℚ)
      * B3) + X ^ 4 * (((-15840 : ℤ) : PowerSeries ℚ) * B + ((614160 : ℤ) : PowerSeries ℚ) * B1
      + ((-657918 : ℤ) : PowerSeries ℚ) * B2 + ((-39573 : ℤ) : PowerSeries ℚ) * B3) + X ^ 6 *
      (((-925344 : ℤ) : PowerSeries ℚ) * B + ((-667224 : ℤ) : PowerSeries ℚ) * B1 + ((-320004 :
      ℤ) : PowerSeries ℚ) * B2 + ((-578124 : ℤ) : PowerSeries ℚ) * B3) + X ^ 8 * (((-1388016 :
      ℤ) : PowerSeries ℚ) * B1 + ((-1850688 : ℤ) : PowerSeries ℚ) * B2 + ((-462672 : ℤ) :
      PowerSeries ℚ) * B3) =
        0 := by
    push_cast
    linear_combination hode'
  have s1 : ∀ p : PowerSeries ℚ, coeff (2 * (k + 4)) (X ^ 2 * p) = coeff (2 * (k + 3)) p := by
    intro p
    rw [coeff_X_pow_mul', if_pos (by omega)]
    congr 1
  have s2 : ∀ p : PowerSeries ℚ, coeff (2 * (k + 4)) (X ^ 4 * p) = coeff (2 * (k + 2)) p := by
    intro p
    rw [coeff_X_pow_mul', if_pos (by omega)]
    congr 1
  have s3 : ∀ p : PowerSeries ℚ, coeff (2 * (k + 4)) (X ^ 6 * p) = coeff (2 * (k + 1)) p := by
    intro p
    rw [coeff_X_pow_mul', if_pos (by omega)]
    congr 1
  have s4 : ∀ p : PowerSeries ℚ, coeff (2 * (k + 4)) (X ^ 8 * p) = coeff (2 * (k + 0)) p := by
    intro p
    rw [coeff_X_pow_mul', if_pos (by omega)]
    congr 1
  have h := congrArg (coeff (2 * (k + 4))) hode
  simp only [map_add, s1, s2, s3, s4, cn, k3, k2, k1, map_zero] at h
  push_cast at h
  linear_combination (1 / 8 : ℚ) * h

end TrinomialDiagonal

open PowerSeries OMA.S_oeis_a025184 TrinomialDiagonal in
theorem OMA.solution : type_of% @OMA.S_oeis_a025184.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨v, W, hv, hW, htri⟩ := series_facts
  have hB : ∀ j : ℕ, coeff (2 * j) (W * v ^ 4 + W) = ((a j : ℤ) : ℚ) := by
    intro j
    have h := htri (2 * j) j
    have e : 2 * (j : ℤ) - ((2 * j : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [e, F_zero, if_pos (by omega), Int.toNat_natCast] at h
    show coeff (2 * j) (W * v ^ 4 + W) = ((T (2 * j) j : ℤ) : ℚ)
    rw [← h]
    congr 1
    linear_combination (-(W * v)) * hv
  have h := ode v W hv hW k
  rw [hB, hB, hB, hB, hB] at h
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  have e4 : k + 4 - 4 = k := by omega
  rw [e1, e2, e3, e4]
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination h
