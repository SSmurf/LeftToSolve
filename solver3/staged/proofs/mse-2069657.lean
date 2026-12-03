import OMAStatements.S_mse_2069657
import Mathlib

open OMA.S_mse_2069657 in
theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j ha h
    have hju : j * (a * (1 - a)) = 432 := by
      rw [div_eq_div_iff ha (by norm_num : (432 : ℝ) ≠ 0)] at h
      linarith
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0] at hju
      norm_num at hju
    rw [eq_div_iff hj0]
    linear_combination (-4 : ℝ) * hju
  · intro k hk
    have hpos : 0 < 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    have hs2 : Real.sqrt (4 * k ^ 2 - 1728 ^ 2) ^ 2 = 4 * k ^ 2 - 1728 ^ 2 := Real.sq_sqrt hpos.le
    have hs0 : 0 < Real.sqrt (4 * k ^ 2 - 1728 ^ 2) := Real.sqrt_pos.2 hpos
    have hlt : Real.sqrt (4 * k ^ 2 - 1728 ^ 2) < -2 * k := by
      by_contra h
      have : (-2 * k) ^ 2 ≤ Real.sqrt (4 * k ^ 2 - 1728 ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (not_lt.1 h) 2
      nlinarith
    have hd : d k = -(2 * k + Real.sqrt (4 * k ^ 2 - 1728 ^ 2)) / 1728 := rfl
    have hdpos : 0 < d k := by
      rw [hd]; apply div_pos <;> linarith
    have hquad : (d k) ^ 2 + (k / 432) * d k + 1 = 0 := by
      rw [hd]
      linear_combination (1 / 1728 ^ 2 : ℝ) * hs2
    refine ⟨hdpos, hquad, ?_⟩
    have hd0 : d k ≠ 0 := hdpos.ne'
    have : d k + (d k)⁻¹ = ((d k) ^ 2 + 1) / d k := by field_simp
    rw [this, div_eq_iff hd0]
    linear_combination hquad
