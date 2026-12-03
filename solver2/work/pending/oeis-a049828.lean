import OMAStatements.S_oeis_a049828
import Mathlib

open OMA.S_oeis_a049828 in
theorem OMA.solution : type_of% @OMA.S_oeis_a049828.main := by
  intro n
  cases n with
  | zero => rfl
  | succ f => cases f <;> simp [eucl, euclAux]
