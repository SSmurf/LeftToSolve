import OMAStatements.S_mo_194606
import Mathlib

open OMA.S_mo_194606 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have h1 := h 13 (by norm_num)
  have hc : Nat.count Nat.Prime 41 = 12 := by decide +kernel
  have hn : Nat.nth Nat.Prime 12 = 41 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  have hp : primorial 41 = 304250263527210 := by decide +kernel
  rw [show 13 - 1 = 12 from rfl, hn, hp] at h1
  norm_num at h1
