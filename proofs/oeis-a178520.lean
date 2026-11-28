import OMAStatements.S_oeis_a178520
import Mathlib

/-!
# Mathar's recurrence for A178520

Differentiating `(G + X^2) (1 - X G) = 1` gives `S G' = -P_X` with
`S = 1 - 2 X G - X^3`. The recurrence is the coefficient of `X^n` in a first-order linear
differential equation `A(X) G + B(X) X G' = C(X)` with polynomial `A`, `B`, `C` (`ode`): after
multiplying by `S`, this is a polynomial identity modulo the equation of `G`.
-/

namespace A178520Proof

open PowerSeries

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem th1 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cP (al be : ℤ) (G : PowerSeries ℚ) (p : ℕ) :
    coeff p ((al : PowerSeries ℚ) * G + (be : PowerSeries ℚ) * (X * d⁄dX ℚ G)) =
      ((al : ℚ) + be * p) * coeff p G := by
  rw [map_add, cn, cn, th1]
  ring

theorem D_ofNat (n : ℕ) [n.AtLeastTwo] :
    d⁄dX ℚ (no_index (OfNat.ofNat n) : PowerSeries ℚ) = 0 := by
  have h := (d⁄dX ℚ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)).map_natCast (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The differential equation satisfied by `G`. -/
theorem ode (G : PowerSeries ℚ) (hP : (-X ^ 3 * G + X ^ 2 - X * G ^ 2 + G - 1) = 0) :
    (((1 : ℤ) : PowerSeries ℚ) * G + ((1 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ G)) +
      X * ((((3 : ℤ) : PowerSeries ℚ) * G + ((1 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ G))) +
      X * (X * ((((11 : ℤ) : PowerSeries ℚ) * G + ((1 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ G)))) +
      X * (X * (X * ((((-43 : ℤ) : PowerSeries ℚ) * G + ((-82 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ G))))) +
      X * (X * (X * (X * ((((-5 : ℤ) : PowerSeries ℚ) * G + ((10 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ G)))))) +
      X * (X * (X * (X * (X * ((((-21 : ℤ) : PowerSeries ℚ) * G + ((42 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ G))))))) +
      X * (X * (X * (X * (X * (X * ((((-2 : ℤ) : PowerSeries ℚ) * G + ((1 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ G)))))))) +
      X * (X * (X * (X * (X * (X * (X * ((((-10 : ℤ) : PowerSeries ℚ) * G + ((5 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ G))))))))) +
      X * (X * (X * (X * (X * (X * (X * (X * ((((-42 : ℤ) : PowerSeries ℚ) * G + ((21 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ G)))))))))) =
      (((1 : ℤ) : PowerSeries ℚ) * X ^ 0 + ((5 : ℤ) : PowerSeries ℚ) * X ^ 1 + ((18 : ℤ) : PowerSeries ℚ) * X ^ 2 + ((-10 : ℤ) : PowerSeries ℚ) * X ^ 3 + ((-38 : ℤ) : PowerSeries ℚ) * X ^ 4 + ((102 : ℤ) : PowerSeries ℚ) * X ^ 5 + ((-15 : ℤ) : PowerSeries ℚ) * X ^ 6 + ((-63 : ℤ) : PowerSeries ℚ) * X ^ 7) := by
  have hS : ((-X ^ 3 - 2 * X * G + 1) : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    have h0 := congrArg constantCoeff hP
    simp at h'
  have h1 := congrArg (d⁄dX ℚ) hP
  generalize hG1 : d⁄dX ℚ G = G1 at h1 ⊢
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg,
      Derivation.map_one_eq_zero, derivative_X, smul_eq_mul, nsmul_eq_mul, D_ofNat, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, hG1, map_zero] at h1
  have r1 : (-X ^ 3 - 2 * X * G + 1) * G1 = (3 * X ^ 2 * G - 2 * X + G ^ 2) := by
    linear_combination h1
  have key : (-X ^ 3 - 2 * X * G + 1) ^ 1 * (
        X ^ 0 * (1 * G + 1 * (X * G1)) +
        X ^ 1 * (3 * G + 1 * (X * G1)) +
        X ^ 2 * (11 * G + 1 * (X * G1)) +
        X ^ 3 * (-43 * G + -82 * (X * G1)) +
        X ^ 4 * (-5 * G + 10 * (X * G1)) +
        X ^ 5 * (-21 * G + 42 * (X * G1)) +
        X ^ 6 * (-2 * G + 1 * (X * G1)) +
        X ^ 7 * (-10 * G + 5 * (X * G1)) +
        X ^ 8 * (-42 * G + 21 * (X * G1)) -
      (-63 * X ^ 7 - 15 * X ^ 6 + 102 * X ^ 5 - 38 * X ^ 4 - 10 * X ^ 3 + 18 * X ^ 2 + 5 * X + 1)) = 0 := by
    have e : (-X ^ 3 - 2 * X * G + 1) ^ 1 * (
        X ^ 0 * (1 * G + 1 * (X * G1)) +
        X ^ 1 * (3 * G + 1 * (X * G1)) +
        X ^ 2 * (11 * G + 1 * (X * G1)) +
        X ^ 3 * (-43 * G + -82 * (X * G1)) +
        X ^ 4 * (-5 * G + 10 * (X * G1)) +
        X ^ 5 * (-21 * G + 42 * (X * G1)) +
        X ^ 6 * (-2 * G + 1 * (X * G1)) +
        X ^ 7 * (-10 * G + 5 * (X * G1)) +
        X ^ 8 * (-42 * G + 21 * (X * G1)) -
      (-63 * X ^ 7 - 15 * X ^ 6 + 102 * X ^ 5 - 38 * X ^ 4 - 10 * X ^ 3 + 18 * X ^ 2 + 5 * X + 1)) =
        (-X ^ 3 - 2 * X * G + 1) ^ 1 * ((-42 * X ^ 8 - 10 * X ^ 7 - 2 * X ^ 6 - 21 * X ^ 5 - 5 * X ^ 4 - 43 * X ^ 3 + 11 * X ^ 2 + 3 * X + 1) * G - (-63 * X ^ 7 - 15 * X ^ 6 + 102 * X ^ 5 - 38 * X ^ 4 - 10 * X ^ 3 + 18 * X ^ 2 + 5 * X + 1)) + (21 * X ^ 8 + 5 * X ^ 7 + X ^ 6 + 42 * X ^ 5 + 10 * X ^ 4 - 82 * X ^ 3 + X ^ 2 + X + 1) * X * (-X ^ 3 - 2 * X * G + 1) ^ 0 * ((-X ^ 3 - 2 * X * G + 1) * G1) := by
      ring
    rw [e, r1]
    linear_combination (-105 * X ^ 8 - 25 * X ^ 7 - 5 * X ^ 6 - 84 * X ^ 5 - 20 * X ^ 4 - 4 * X ^ 3 + 21 * X ^ 2 + 5 * X + 1) * hP
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h (pow_ne_zero _ hS)
  · push_cast
    linear_combination h

end A178520Proof

open PowerSeries A178520Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a178520.main := by
  intro G hG n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  have hP : (-X ^ 3 * G + X ^ 2 - X * G ^ 2 + G - 1) = 0 := by
    linear_combination hG
  have h := congrArg (coeff (k + 8)) (ode G hP)
  have hX : ∀ i : ℕ, i < 8 → coeff (k + 8) (X ^ i : PowerSeries ℚ) = 0 := by
    intro i hi
    rw [coeff_X_pow, if_neg (by omega)]
  have hC : coeff (k + 8) ((((1 : ℤ) : PowerSeries ℚ) * X ^ 0 + ((5 : ℤ) : PowerSeries ℚ) * X ^ 1 + ((18 : ℤ) : PowerSeries ℚ) * X ^ 2 + ((-10 : ℤ) : PowerSeries ℚ) * X ^ 3 + ((-38 : ℤ) : PowerSeries ℚ) * X ^ 4 + ((102 : ℤ) : PowerSeries ℚ) * X ^ 5 + ((-15 : ℤ) : PowerSeries ℚ) * X ^ 6 + ((-63 : ℤ) : PowerSeries ℚ) * X ^ 7) : PowerSeries ℚ) = 0 := by
    simp only [map_add, cn]
    rw [hX 0 (by omega), hX 1 (by omega), hX 2 (by omega), hX 3 (by omega), hX 4 (by omega), hX 5 (by omega), hX 6 (by omega), hX 7 (by omega)]
    ring
  rw [hC, map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, cP, cP, cP, cP, cP, cP, cP, cP, cP] at h
  have e1 : k + 8 - 1 = k + 7 := by omega
  have e2 : k + 8 - 2 = k + 6 := by omega
  have e3 : k + 8 - 3 = k + 5 := by omega
  have e4 : k + 8 - 4 = k + 4 := by omega
  have e5 : k + 8 - 5 = k + 3 := by omega
  have e6 : k + 8 - 6 = k + 2 := by omega
  have e7 : k + 8 - 7 = k + 1 := by omega
  have e8 : k + 8 - 8 = k := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  push_cast at h ⊢
  linear_combination h
