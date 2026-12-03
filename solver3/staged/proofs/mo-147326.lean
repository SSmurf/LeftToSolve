import OMAStatements.S_mo_147326
import Mathlib

open OMA.S_mo_147326 in
set_option maxRecDepth 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_147326.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> decide +kernel
