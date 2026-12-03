import OMAStatements.S_mo_78829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_78829.main := by
  unfold OMA.S_mo_78829.admissible
  refine ⟨by decide +kernel, {(0, 1), (1, 2), (2, 0)}, by decide +kernel⟩
