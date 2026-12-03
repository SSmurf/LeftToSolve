import OMAStatements.S_mo_136886
import Mathlib

open OMA.S_mo_136886 in
theorem OMA.solution : type_of% @OMA.S_mo_136886.main := by
  intro z a b
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (hd.mul_right b), fun p hp hd => h p hp (hd.mul_left a)⟩
  · rintro ⟨ha, hb⟩ p hp hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact ha p hp h
    · exact hb p hp h
