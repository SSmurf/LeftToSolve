import OMAStatements.S_mo_507683
import Mathlib

open OMA.S_mo_507683 in
theorem OMA.solution : type_of% @OMA.S_mo_507683.main := by
  refine ⟨Unit, inferInstance, inferInstance, {1}, ⊤, ?_, ?_, ?_, 1, 0, Nat.one_pos, ?_⟩
  · intro g _
    simp
  · intro g
    exact ⟨0, [], by simp, rfl, rfl⟩
  · intro g
    exact Set.toFinite _
  · intro n hn
    have hw : ∀ g : Unit, wordLength ({1} : Finset Unit) g = 0 := fun g =>
      Nat.sInf_eq_zero.2 (Or.inl ⟨[], by simp, rfl, rfl⟩)
    have hempty : {g : Unit | wordLength ({1} : Finset Unit) g = n} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hw]
      omega
    unfold growth
    rw [hempty, Set.image_empty, csSup_empty]
    exact Nat.zero_le _
