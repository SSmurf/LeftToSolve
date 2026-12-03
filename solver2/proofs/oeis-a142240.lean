import OMAStatements.S_oeis_a142240
import Mathlib

open OMA.S_oeis_a142240 in
theorem OMA.solution : type_of% @OMA.S_oeis_a142240.main := by
  intro n _
  unfold a
  split_ifs
  · left; rfl
  · right; omega
