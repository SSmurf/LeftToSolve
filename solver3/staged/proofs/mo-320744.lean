import OMAStatements.S_mo_320744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320744.main := by
  rintro ⟨g, hg⟩
  have hdet : Matrix.det (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simp [Matrix.det_fin_two]
  set M : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨!![2, 0; 0, 1 / 2], hdet⟩ with hM
  have hmem : g * M * g⁻¹ ∈ (fun M => g * M * g⁻¹) ''
      {M : Matrix.SpecialLinearGroup (Fin 2) ℝ | (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
        (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0} :=
    ⟨M, ⟨by simp [hM], by simp [hM]⟩, rfl⟩
  rw [hg] at hmem
  obtain ⟨h1, h2⟩ := hmem
  have htr : Matrix.trace ((g * M * g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = 5 / 2 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    simp [hM, Matrix.trace_fin_two]
    norm_num
  have hd := (g * M * g⁻¹).det_coe
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two] at htr
  set N := ((g * M * g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  have h1' : N 0 0 = N 1 1 := h1
  have h2' : N 0 1 = -N 1 0 := h2
  have ha : N 0 0 = 5 / 4 := by linarith
  rw [h2', ← h1', ha] at hd
  nlinarith [sq_nonneg (N 1 0)]
