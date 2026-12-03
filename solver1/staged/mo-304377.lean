import OMAStatements.S_mo_304377
import Mathlib

open Matrix

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_304377.main := by
  intro v u c hv hu hc
  have key : det (of ![(v 0 ⨯₃ v 1) ⨯₃ (v 3 ⨯₃ v 4), (v 1 ⨯₃ v 2) ⨯₃ (v 4 ⨯₃ v 5),
      (v 2 ⨯₃ v 3) ⨯₃ (v 5 ⨯₃ v 0)]) =
      - det (of ![![v 0 0 ^ 2, v 0 1 ^ 2, v 0 2 ^ 2, v 0 0 * v 0 1, v 0 1 * v 0 2, v 0 2 * v 0 0],
        ![v 1 0 ^ 2, v 1 1 ^ 2, v 1 2 ^ 2, v 1 0 * v 1 1, v 1 1 * v 1 2, v 1 2 * v 1 0],
        ![v 2 0 ^ 2, v 2 1 ^ 2, v 2 2 ^ 2, v 2 0 * v 2 1, v 2 1 * v 2 2, v 2 2 * v 2 0],
        ![v 3 0 ^ 2, v 3 1 ^ 2, v 3 2 ^ 2, v 3 0 * v 3 1, v 3 1 * v 3 2, v 3 2 * v 3 0],
        ![v 4 0 ^ 2, v 4 1 ^ 2, v 4 2 ^ 2, v 4 0 * v 4 1, v 4 1 * v 4 2, v 4 2 * v 4 0],
        ![v 5 0 ^ 2, v 5 1 ^ 2, v 5 2 ^ 2, v 5 0 * v 5 1, v 5 1 * v 5 2, v 5 2 * v 5 0]] : Matrix (Fin 6) (Fin 6) ℝ) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
      Matrix.of_apply, Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
      Fin.sum_univ_zero, Matrix.det_fin_zero, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons,
      Matrix.tail_cons, Fin.val_zero, Fin.val_succ, pow_zero]
    ring
  have hrow : ∀ i, v i 0 ^ 2 * (c ^ 2 - u 0 ^ 2) + v i 1 ^ 2 * (c ^ 2 - u 1 ^ 2) +
      v i 2 ^ 2 * (c ^ 2 - u 2 ^ 2) + v i 0 * v i 1 * (-2 * u 0 * u 1) +
      v i 1 * v i 2 * (-2 * u 1 * u 2) + v i 2 * v i 0 * (-2 * u 2 * u 0) = 0 := by
    intro i
    have h1 := hv i
    have h2 := hc i
    simp only [dotProduct, Fin.sum_univ_three] at h1 h2
    linear_combination c ^ 2 * h1 - (u 0 * v i 0 + u 1 * v i 1 + u 2 * v i 2 + c) * h2
  have hdet : det (of ![![v 0 0 ^ 2, v 0 1 ^ 2, v 0 2 ^ 2, v 0 0 * v 0 1, v 0 1 * v 0 2, v 0 2 * v 0 0],
        ![v 1 0 ^ 2, v 1 1 ^ 2, v 1 2 ^ 2, v 1 0 * v 1 1, v 1 1 * v 1 2, v 1 2 * v 1 0],
        ![v 2 0 ^ 2, v 2 1 ^ 2, v 2 2 ^ 2, v 2 0 * v 2 1, v 2 1 * v 2 2, v 2 2 * v 2 0],
        ![v 3 0 ^ 2, v 3 1 ^ 2, v 3 2 ^ 2, v 3 0 * v 3 1, v 3 1 * v 3 2, v 3 2 * v 3 0],
        ![v 4 0 ^ 2, v 4 1 ^ 2, v 4 2 ^ 2, v 4 0 * v 4 1, v 4 1 * v 4 2, v 4 2 * v 4 0],
        ![v 5 0 ^ 2, v 5 1 ^ 2, v 5 2 ^ 2, v 5 0 * v 5 1, v 5 1 * v 5 2, v 5 2 * v 5 0]] : Matrix (Fin 6) (Fin 6) ℝ) = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨![c ^ 2 - u 0 ^ 2, c ^ 2 - u 1 ^ 2, c ^ 2 - u 2 ^ 2, -2 * u 0 * u 1,
      -2 * u 1 * u 2, -2 * u 2 * u 0], ?_, ?_⟩
    · intro h
      apply hu
      have e0 : c ^ 2 - u 0 ^ 2 = 0 := congr_fun h 0
      have e1 : c ^ 2 - u 1 ^ 2 = 0 := congr_fun h 1
      have e2 : c ^ 2 - u 2 ^ 2 = 0 := congr_fun h 2
      have e3 : -2 * u 0 * u 1 = 0 := congr_fun h 3
      have hc2 : c ^ 2 * c ^ 2 = 0 := by
        linear_combination c ^ 2 * e0 + u 0 ^ 2 * e1 - (u 0 * u 1 / 2) * e3
      have hc0 : c ^ 2 = 0 := mul_self_eq_zero.mp hc2
      have h0 : u 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linear_combination hc0 - e0)
      have h1 : u 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linear_combination hc0 - e1)
      have h2 : u 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linear_combination hc0 - e2)
      funext k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    · funext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linear_combination hrow 0
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linear_combination hrow 1
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linear_combination hrow 2
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linear_combination hrow 3
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linear_combination hrow 4
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linear_combination hrow 5
  rw [key, hdet, neg_zero]
