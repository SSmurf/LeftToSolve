import OMAStatements.S_mo_286057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286057.main := by
  intro ε _ _ Γ w h
  exfalso
  obtain ⟨u, hu⟩ := h 1 0
  exact hu.ne (Subsingleton.elim _ _)
