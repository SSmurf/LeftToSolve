import OMAStatements.S_mo_458321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi h1 h2
  refine ⟨fun h => ⟨by linarith, h2, by ring⟩, fun h => ⟨h1, by linarith [not_le.1 h], by ring⟩⟩
