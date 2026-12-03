import OMAStatements.S_mo_214373
import Mathlib

namespace OMA.S_mo_214373.Proof

def bz (p : Bool) : ZMod 3 := if p then 1 else 0

theorem bz_ap : ∀ p q r : Bool, bz p + bz p = bz q + bz r → p = q ∧ p = r := by decide

theorem bz_inj : ∀ p q : Bool, bz p = bz q → p = q := by decide

end OMA.S_mo_214373.Proof

open OMA.S_mo_214373.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_214373.main := by
  intro n
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i m => bz (e i m), ?_, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    funext m
    exact bz_inj _ _ (congrFun hij m)
  · intro i m
    show bz (e i m) = 0 ∨ bz (e i m) = 1
    cases e i m
    · left; rfl
    · right; rfl
  · intro i j k hne heq
    apply hne
    have h1 : ∀ m, e i m = e j m ∧ e i m = e k m := fun m => bz_ap _ _ _ (congrFun heq m)
    have hij : i = j := e.injective (funext fun m => (h1 m).1)
    have hik : i = k := e.injective (funext fun m => (h1 m).2)
    exact ⟨hij, hij ▸ hik⟩
