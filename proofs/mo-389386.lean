import OMAStatements.S_mo_389386
import Mathlib

open OMA.S_mo_389386 in
theorem OMA.solution : type_of% @OMA.S_mo_389386.main := by
  refine ⟨1, 2, ![fun _ => 1, fun _ => 2], by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨![1, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · simp
    · have : weighted ![fun _ : Fin 1 => (1 : ℝ), fun _ => 2] ![1, 0] = 1 := by
        ext i j
        fin_cases i; fin_cases j
        simp [weighted, outer, Fin.sum_univ_two, Matrix.vecMulVec]
      rw [this]; exact Matrix.PosDef.one
  · rintro ⟨a, -, -, hpd, heq⟩
    have h := heq 0 1 (by decide)
    obtain ⟨W, hW⟩ : ∃ W, W = weighted ![fun _ : Fin 1 => (1 : ℝ), fun _ => 2] a := ⟨_, rfl⟩
    rw [← hW] at h hpd
    have hdet : IsUnit W.det := (hpd.det_pos).ne'.isUnit
    have hinv : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hdet
    have h00 := congrFun (congrFun hinv 0) 0
    simp [Matrix.mul_apply] at h00
    simp [Matrix.trace, Matrix.mul_apply, outer, Matrix.vecMulVec] at h
    have h0 : (W 0 0)⁻¹ = 0 := by linarith
    rw [h0] at h00
    simp at h00
