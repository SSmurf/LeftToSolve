import OMAStatements.S_mo_86546
import Mathlib

open OMA.S_mo_86546 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_86546.main := by
  intro a b h
  have ha : a ≤ 12 := by omega
  interval_cases a <;> (have hb : b ≤ 12 := by omega) <;> interval_cases b <;>
    first | (exfalso; omega) | decide +kernel
