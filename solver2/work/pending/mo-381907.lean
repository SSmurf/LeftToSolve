import OMAStatements.S_mo_381907
import Mathlib

namespace OMA.Aux381907

lemma seven : ∀ h : Fin 4, ∑ i : Fin 4, (if i = h then 1 else 2) = 7 := by decide

end OMA.Aux381907

open OMA.S_mo_381907 OMA.Aux381907 in
theorem OMA.solution : type_of% @OMA.S_mo_381907.main := by
  rintro n hn ⟨c, hprop, heq⟩
  have hhub : (Finset.univ.filter fun v : Fin (n+1) => c v = c 0) = {0} := by
    ext v
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hv⟩
      by_contra hne
      have hadj : adj n 0 v := ⟨fun h => hne h.symm, Or.inl rfl⟩
      exact hprop 0 v hadj hv.symm
    · rintro rfl
      exact ⟨Finset.mem_univ _, rfl⟩
  have hsmall : ∀ i : Fin 4, (Finset.univ.filter fun v : Fin (n+1) => c v = i).card
      ≤ (if i = c 0 then 1 else 2) := by
    intro i
    split_ifs with hi
    · rw [hi, hhub, Finset.card_singleton]
    · have := heq i (c 0)
      rw [hhub, Finset.card_singleton] at this
      exact this
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (n+1))))
    (t := (Finset.univ : Finset (Fin 4))) (f := c) (fun x _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hle := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hsmall i)
  rw [seven (c 0)] at hle
  omega
