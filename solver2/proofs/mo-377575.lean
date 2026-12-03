import OMAStatements.S_mo_377575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377575.main := by
  rintro ⟨Q, U, hQ, hU, hM⟩
  have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.mp hQ
  have hMQ : !![2 * Complex.I, 1; 1, 0] * Q = Q * U := by
    rw [hM, Matrix.mul_assoc, hQ', Matrix.mul_one]
  have hU10 : U 1 0 = 0 := hU 1 0 (by decide)
  have e1 := congrFun (congrFun hMQ 0) 0
  have e2 := congrFun (congrFun hMQ 1) 0
  have e3 := congrFun (congrFun hQ' 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, hU10] at e1 e2 e3
  have hb : Q 1 0 * (U 0 0 - Complex.I) ^ 2 = 0 := by
    linear_combination (-1 : ℂ) * e1 - (U 0 0 - 2 * Complex.I) * e2 + Q 1 0 * Complex.I_sq
  rcases mul_eq_zero.mp hb with h0 | h0
  · rw [h0] at e2 e3
    simp at e2
    rw [e2] at e3
    simp at e3
  · have hu : U 0 0 = Complex.I := by
      have := pow_eq_zero_iff (two_ne_zero) |>.mp h0
      linear_combination this
    rw [hu] at e2
    have : (1 : ℂ) = 0 := by
      linear_combination (-1 : ℂ) * e3 + (Q 0 0 + Q 1 0 * Complex.I) * e2 + (Q 1 0) ^ 2 * Complex.I_sq
    exact one_ne_zero this
