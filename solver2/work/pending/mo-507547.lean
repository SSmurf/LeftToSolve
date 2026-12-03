import OMAStatements.S_mo_507547
import Mathlib

open OMA.S_mo_507547 in
theorem OMA.solution : type_of% @OMA.S_mo_507547.main := by
  constructor
  · unfold SquareSummed
    decide +kernel
  · intro A hA
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    by_contra hne
    obtain ⟨r, hr⟩ := hA a ha.1 b hb.1 hne
    nlinarith [mul_self_nonneg r]
