import OMAStatements.S_mo_407341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407341.main := by
  intro a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_407341.S, Matrix.det_fin_two_of]
  · simp [OMA.S_mo_407341.T, Matrix.det_fin_two_of]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_407341.S, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_407341.T, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_407341.S, OMA.S_mo_407341.T, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp
