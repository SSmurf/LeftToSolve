import OMAStatements.S_mo_510869
import Mathlib

open OMA.S_mo_510869 in
theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨2, -2, -1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have h2 : (2 : ℝ) = (r : ℝ) * (r : ℝ) := by exact_mod_cast hr
    have h3 : Real.sqrt 2 = ((|r| : ℚ) : ℝ) := by
      rw [h2, Real.sqrt_mul_self_eq_abs]
      push_cast
      rfl
    exact irrational_sqrt_two.ne_rat _ h3
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
