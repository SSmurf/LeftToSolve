import OMAStatements.S_mo_388982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_388982.main := by
  intro M m x h8 h
  have h' : x ^ 2 ≡ m ^ 2 + 2 [MOD 8] := Nat.ModEq.of_dvd h8 h
  have hz : ((x ^ 2 : ℕ) : ZMod 8) = ((m ^ 2 + 2 : ℕ) : ZMod 8) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  push_cast at hz
  have key : ∀ a b : ZMod 8, a ^ 2 ≠ b ^ 2 + 2 := by decide
  exact key _ _ hz
