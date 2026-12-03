import OMAStatements.S_mo_42046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42046.main := by
  intro b m n hb h
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (pow_pos (by omega) m) h)
