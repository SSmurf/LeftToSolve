import OMAStatements.S_mo_38221
import Mathlib

namespace OMA.Aux38221
open OMA.S_mo_38221

theorem mem_boundary (n p r : ℕ) (x : Finset (Fin n)) :
    x ∈ boundary n (ball n p) r ↔ p < x.card ∧ x.card ≤ p + r := by
  simp only [boundary, ball, Finset.mem_filter, Finset.mem_univ, true_and, OMA.S_mo_38221.dist]
  constructor
  · rintro ⟨h1, y, hy, hyr⟩
    have hp : p < x.card := by
      by_contra hc
      have := h1 x (by omega)
      simp at this
    refine ⟨hp, ?_⟩
    have hsub : x ⊆ y ∪ symmDiff x y := by
      intro a ha
      by_cases hay : a ∈ y
      · exact Finset.mem_union_left _ hay
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.2 (Or.inl ⟨ha, hay⟩))
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  · rintro ⟨hp, hr⟩
    constructor
    · intro y hy
      rw [Finset.card_pos]
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : x = y := symmDiff_eq_bot.1 hne
      subst this; omega
    · obtain ⟨y, hyx, hyc⟩ := Finset.exists_subset_card_eq (by omega : p ≤ x.card)
      refine ⟨y, by omega, ?_⟩
      have : symmDiff x y = x \ y := by
        rw [symmDiff_def, Finset.sdiff_eq_empty_iff_subset.2 hyx]; simp
      rw [this, Finset.card_sdiff_of_subset hyx]; omega

end OMA.Aux38221

open OMA.Aux38221 OMA.S_mo_38221 in
theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  have hset : boundary n (ball n p) r = ball n (p + r) \ ball n p := by
    ext x
    rw [mem_boundary]
    simp only [ball, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  refine ⟨hset, ?_⟩
  have hmaps : ((boundary n (ball n p) r : Finset _) : Set (Finset (Fin n))).MapsTo
      Finset.card (Finset.Ioc p (p + r)) := by
    intro x hx
    have := (mem_boundary n p r x).1 hx
    simpa [Finset.mem_Ioc] using this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Ioc] at hi
  have : (boundary n (ball n p) r).filter (fun a => a.card = i)
      = Finset.powersetCard i Finset.univ := by
    ext x
    rw [Finset.mem_filter, mem_boundary, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, h⟩; exact ⟨Finset.subset_univ _, h⟩
    · rintro ⟨_, h⟩; exact ⟨by omega, h⟩
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
