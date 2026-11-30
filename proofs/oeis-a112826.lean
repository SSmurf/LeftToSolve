import OMAStatements.S_oeis_a112826
import Mathlib

open OMA.S_oeis_a112826 in
theorem OMA.solution : type_of% @OMA.S_oeis_a112826.main := by
  intro m hm N _ _ ⟨p, q, _, _, hpq, hq, hmq, _, _⟩
  have h58 : 58 ≤ m := by
    simp only [conjecturedZeros, Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  omega
