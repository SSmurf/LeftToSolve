import OMAStatements.S_mo_202645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  intro x hx h
  have hq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int, zpow_neg, zpow_natCast] at h
  have hdvd : ((2 : ℕ) : ℤ) ^ padicValInt 2 x ∣ x := padicValInt_dvd x
  have hle : ((2 : ℕ) : ℤ) ^ padicValInt 2 x ≤ |x| :=
    Int.le_of_dvd (abs_pos.2 hx) ((dvd_abs _ _).2 hdvd)
  have hle' : (((2 : ℕ) : ℚ)) ^ padicValInt 2 x ≤ |(x : ℚ)| := by exact_mod_cast hle
  have hpos : (0 : ℚ) < ((2 : ℕ) : ℚ) ^ padicValInt 2 x := by positivity
  rw [← div_eq_mul_inv, div_lt_one hpos] at h
  linarith
