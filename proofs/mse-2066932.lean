import OMAStatements.S_mse_2066932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h11' : Real.sqrt (Real.sqrt 11) ^ 2 = Real.sqrt 11 := Real.sq_sqrt (Real.sqrt_nonneg _)
  refine ⟨?_, by linear_combination 9 * h3, by linear_combination 4 * h7, ?_⟩
  · intro s u v
    have hu : u = 2241 - 1584 * s := by
      have hne : (1 + s) ^ 4 ≠ 0 := by positivity
      show 9 * (1 - 2 * s) ^ 2 / (1 + s) ^ 4 = _
      rw [div_eq_iff hne]
      linear_combination (1584 * s ^ 3 + 4095 * s ^ 2 + 3708 * s + 1116) * hs
    have hv : v = (3 * s + 6) / 8 := by
      have hne : (4 * s) ≠ 0 := by positivity
      show 3 / (4 * s) * (1 + s) = _
      rw [div_mul_eq_mul_div, div_eq_div_iff hne (by norm_num)]
      linear_combination (-12 : ℝ) * hs
    rw [hu, hv]
    constructor
    · linear_combination (1584 ^ 2 : ℝ) * hs
    · linear_combination (9 / 2 : ℝ) * hs
  · have h4 : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
      calc Real.sqrt (Real.sqrt 11) ^ 4 = (Real.sqrt (Real.sqrt 11) ^ 2) ^ 2 := by ring
        _ = 11 := by rw [h11', h11]
    linear_combination 81 * h4
