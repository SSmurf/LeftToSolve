import OMAStatements.S_oeis_a185726
import Mathlib

namespace OMA.S_oeis_a185726.Proof
open Polynomial

noncomputable def S0 : ℚ[X] := C 2 * X ^ 2 + C (-1) * X + C 1

noncomputable def Q' : ℚ[X] :=
  -64 * X ^ 6 + 224 * X ^ 5 - 240 * X ^ 4 + 24 * X ^ 3 + 132 * X ^ 2 - 202 * X + 217

noncomputable def R' : ℚ[X] := C (-93) * X + C (-89)

lemma S0_eq : S0 = 2 * X ^ 2 - X + 1 := by
  simp only [S0, map_neg, map_one, map_ofNat]
  ring

lemma R'_eq : R' = -93 * X - 89 := by
  simp only [R', map_neg, map_ofNat]
  ring

lemma div_id : 128 * (annihilator * numerator) = S0 * Q' + R' := by
  rw [S0_eq, R'_eq, annihilator, numerator, Q']
  ring

lemma no_div (D : ℚ[X]) (h : S0 * D = annihilator * numerator) : False := by
  have h1 : S0 * (128 * D - Q') = R' := by linear_combination 128 * h + div_id
  have hS0 : S0.natDegree = 2 := natDegree_quadratic (by norm_num)
  have hR : R'.natDegree ≤ 1 := natDegree_linear_le
  by_cases hz : 128 * D - Q' = 0
  · rw [hz, mul_zero] at h1
    have h2 := congrArg (fun p : ℚ[X] => p.coeff 0) h1
    simp [R'] at h2
  · have hS0ne : S0 ≠ 0 := by
      intro h0
      rw [h0] at hS0
      simp at hS0
    have h3 := natDegree_mul hS0ne hz
    rw [h1] at h3
    omega

end OMA.S_oeis_a185726.Proof

open OMA.S_oeis_a185726 OMA.S_oeis_a185726.Proof Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  rintro ⟨F, D, S, hM, hD, hS⟩
  have hSD : S * D = annihilator * numerator := by
    apply Polynomial.coe_injective (R := ℚ)
    push_cast
    rw [← hS, ← hD]
    ring
  have hP0 : annihilator * numerator ≠ 0 := by
    intro h
    have h2 := congrArg (eval 0) h
    simp [annihilator, numerator] at h2
  have hSne : S ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hSD
    exact hP0 hSD.symm
  have hDne : D ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hSD
    exact hP0 hSD.symm
  have hdeg : S.natDegree ≤ 8 := by
    have h1 := natDegree_mul hSne hDne
    rw [hSD] at h1
    have h2 : (annihilator * numerator).natDegree ≤ 8 := by
      unfold annihilator numerator
      compute_degree
    omega
  have f0 : PowerSeries.coeff 0 F = 1 := by rw [hM 0 (by norm_num)]; rfl
  have f1 : PowerSeries.coeff 1 F = 3 := by rw [hM 1 (by norm_num)]; rfl
  have f2 : PowerSeries.coeff 2 F = 8 := by rw [hM 2 (by norm_num)]; rfl
  have f3 : PowerSeries.coeff 3 F = 18 := by rw [hM 3 (by norm_num)]; rfl
  have f4 : PowerSeries.coeff 4 F = 35 := by rw [hM 4 (by norm_num)]; rfl
  have f5 : PowerSeries.coeff 5 F = 61 := by rw [hM 5 (by norm_num)]; rfl
  have f6 : PowerSeries.coeff 6 F = 98 := by rw [hM 6 (by norm_num)]; rfl
  have f7 : PowerSeries.coeff 7 F = 148 := by rw [hM 7 (by norm_num)]; rfl
  have f8 : PowerSeries.coeff 8 F = 213 := by rw [hM 8 (by norm_num)]; rfl
  have f9 : PowerSeries.coeff 9 F = 295 := by rw [hM 9 (by norm_num)]; rfl
  have hA : annihilator = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4 := by
    unfold annihilator
    ring
  have hcoef : ∀ k < 10, S.coeff k = S0.coeff k := by
    intro k hk
    have e : S.coeff k = PowerSeries.coeff k ((annihilator : PowerSeries ℚ) * F) := by
      rw [hS, Polynomial.coeff_coe]
    rw [e, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe]
    interval_cases k <;>
      simp [Finset.sum_range_succ, hA, S0, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, coeff_X_pow,
        coeff_X, coeff_one] <;> norm_num
  have hSS : S = S0 := by
    ext k
    by_cases hk : k < 10
    · exact hcoef k hk
    · have hS0 : S0.natDegree = 2 := natDegree_quadratic (by norm_num)
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [hSS] at hSD
  exact no_div D hSD
