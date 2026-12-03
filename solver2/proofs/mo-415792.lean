import OMAStatements.S_mo_415792
import Mathlib

open Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_415792.main := by
  have h1 : (fun n : ℕ => (n : ℝ) ^ (n - 2) / (n.factorial : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) ^ (n - 2) / (Real.sqrt (2 * n * Real.pi) * (n / Real.exp 1) ^ n)) :=
    IsEquivalent.div IsEquivalent.refl Stirling.factorial_isEquivalent_stirling
  refine h1.congr_right ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hN : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpow : (n:ℝ)^n = (n:ℝ)^(n-2) * (n:ℝ)^2 := by
    rw [← pow_add]
    congr 1
    omega
  have hsq : Real.sqrt (2 * n * Real.pi) = Real.sqrt (2 * Real.pi) * Real.sqrt n := by
    rw [show (2:ℝ) * n * Real.pi = (2 * Real.pi) * n by ring, Real.sqrt_mul (by positivity)]
  have h52 : (n:ℝ)^(-(5/2:ℝ)) = 1 / ((n:ℝ)^2 * Real.sqrt n) := by
    rw [Real.rpow_neg hN.le, show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add hN,
      Real.rpow_two, ← Real.sqrt_eq_rpow, one_div]
  have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hs2 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hp : (n:ℝ)^(n-2) ≠ 0 := pow_ne_zero _ hN.ne'
  have he : Real.exp n ≠ 0 := (Real.exp_pos _).ne'
  rw [hsq, div_pow, Real.exp_one_pow, hpow, h52]
  field_simp
