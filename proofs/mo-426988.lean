import OMAStatements.S_mo_426988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hprime hcover a
  constructor
  · rintro ⟨t, ht, hh⟩
    exact (hprime t ht).2.1 a hh
  · rintro ⟨t, ht, hh⟩
    obtain ⟨row, hr, hsub⟩ := hcover t ht
    exact ⟨row, hr, fun lit hl => hh lit (hsub hl)⟩
