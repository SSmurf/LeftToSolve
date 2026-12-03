import OMAStatements.S_mo_487112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487112.main := by
  intro p hp h2 hmod
  have : Fact p.Prime := ⟨hp⟩
  apply Nat.sInf_le
  refine ⟨by omega, ?_⟩
  have hodd : 2 * ((p - 1) / 2) = p - 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · omega
  rw [hodd]
  refine hmod.trans ?_
  have hw : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have : (((p - 1).factorial : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by
    push_cast
    exact hw
  exact ((ZMod.intCast_eq_intCast_iff _ _ _).1 this).symm
