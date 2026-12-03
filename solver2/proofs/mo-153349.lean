import OMAStatements.S_mo_153349
import Mathlib

namespace OMA.Aux153349

open OMA.S_mo_153349

universe u v

lemma key (I : Type u) [Infinite I] (willing : Ordinal.{v} → Set I → I → Prop) :
    ∀ day : Ordinal.{v}, ∀ blue : Set I, blueᶜ.Finite → ∀ i, ¬ raises willing day blue i := by
  intro day
  induction day using WellFoundedLT.induction with
  | ind day ih =>
    intro blue hb i h
    rw [raises] at h
    obtain ⟨-, h2⟩ := h
    have hfin : ({j | j ∈ blue ↔ j ≠ i} : Set I)ᶜ.Finite := by
      refine (hb.union (Set.finite_singleton i)).subset ?_
      intro j hj
      by_cases hji : j = i
      · exact Or.inr hji
      · left
        intro hjb
        exact hj (iff_of_true hjb hji)
    have hne : ({j | j ∈ blue ↔ j ≠ i} : Set I).Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      rw [hcon, Set.compl_empty] at hfin
      exact Set.infinite_univ hfin
    have h3 := h2 {j | j ∈ blue ↔ j ≠ i} hne
      (fun j hj => by
        change (j ∈ blue ↔ j ≠ i) ↔ j ∈ blue
        exact ⟨fun h => h.2 hj, fun h => iff_of_true h hj⟩)
      (fun d hd j _ => iff_of_false (ih d hd _ hfin j) (ih d hd blue hb j))
    have h4 : (i ∈ blue ↔ i ≠ i) ↔ i ∈ blue := h3
    by_cases hib : i ∈ blue
    · exact (h4.2 hib).1 hib rfl
    · exact hib (h4.1 (iff_of_false hib (fun h => h rfl)))

end OMA.Aux153349

theorem OMA.solution : type_of% @OMA.S_mo_153349.main := by
  intro I _ willing h
  obtain ⟨day, i, hr⟩ := h
  exact OMA.Aux153349.key I willing day Set.univ (by simp) i hr
