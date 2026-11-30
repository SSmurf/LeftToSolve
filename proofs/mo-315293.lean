import OMAStatements.S_mo_315293
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315293.main) := by
  intro h
  have hA2 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hns : ¬ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    intro hs
    have := congrFun (congrFun hs 0) 1
    simp [Matrix.transpose_apply] at this
  have hsplit : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.Splits := by
    have : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly = Polynomial.X ^ 2 := by
      rw [Matrix.charpoly_fin_two]
      simp [Matrix.trace_fin_two, Matrix.det_fin_two]
    rw [this]
    exact Polynomial.Splits.X_pow 2
  obtain ⟨P, hP⟩ := h 2 _ hns hsplit
  have hSS : (P.val * !![0, 1; 0, 0] * (P⁻¹).val) * (P.val * !![0, 1; 0, 0] * (P⁻¹).val) = 0 := by
    have : (P⁻¹).val * P.val = 1 := P.inv_mul
    calc (P.val * !![0, 1; 0, 0] * (P⁻¹).val) * (P.val * !![0, 1; 0, 0] * (P⁻¹).val)
        = P.val * (!![0, 1; 0, 0] * ((P⁻¹).val * P.val) * !![0, 1; 0, 0]) * (P⁻¹).val := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [this, Matrix.mul_one, hA2]; simp
  have hS0 : P.val * !![0, 1; 0, 0] * (P⁻¹).val = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero, Matrix.conjTranspose_eq_transpose_of_trivial, hP.eq]
    exact hSS
  have hA0 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    have h1 : (P⁻¹).val * (P.val * !![0, 1; 0, 0] * (P⁻¹).val) * P.val = 0 := by rw [hS0]; simp
    have h2 : (P⁻¹).val * P.val = 1 := P.inv_mul
    have h3 : (P⁻¹).val * (P.val * !![0, 1; 0, 0] * (P⁻¹).val) * P.val
        = ((P⁻¹).val * P.val) * !![0, 1; 0, 0] * ((P⁻¹).val * P.val) := by
      simp only [Matrix.mul_assoc]
    rw [h3, h2, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1
  have := congrFun (congrFun hA0 0) 1
  simp at this
