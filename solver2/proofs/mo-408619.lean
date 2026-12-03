import OMAStatements.S_mo_408619
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408619.main := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i => ?_, ?_⟩
  · fin_cases i <;> simp [OMA.S_mo_408619.A]
  · fin_cases i <;> fin_cases j <;> simp_all [OMA.S_mo_408619.A]
  · fin_cases i <;> simp [OMA.S_mo_408619.A, Finset.sum_filter, Fin.sum_univ_two]
  · simp [OMA.S_mo_408619.A, Matrix.det_fin_two_of]
