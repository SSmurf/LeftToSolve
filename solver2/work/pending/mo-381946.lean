import OMAStatements.S_mo_381946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381946.main := by
  intro n I
  exact (isNoetherianRing_iff_ideal_fg _).mp inferInstance I
