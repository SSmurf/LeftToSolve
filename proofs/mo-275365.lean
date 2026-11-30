import OMAStatements.S_mo_275365
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275365.main) := by
  intro h
  have h1 := h 3 2 (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.choose] at h1
