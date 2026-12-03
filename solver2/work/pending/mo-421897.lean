import OMAStatements.S_mo_421897
import Mathlib

namespace OMA.Aux421897

open OMA.S_mo_421897 Finset

open Classical in
noncomputable def U {n : ℕ} (k : ℕ) (S : Finset (Equiv.Perm (Fin n))) : Finset (Fin n × Fin n) :=
  (pairs n).filter (fun ab => ∀ p ∈ S, k < gap p ab.1 ab.2)

lemma mem_avoiding {n k : ℕ} (T : Finset (Fin n × Fin n)) (p : Equiv.Perm (Fin n)) :
    p ∈ avoiding k T ↔ ∀ ab ∈ T, k < gap p ab.1 ab.2 := by
  unfold avoiding
  simp

open Classical in
lemma sub_iff {n k : ℕ} (S : Finset (Equiv.Perm (Fin n))) (T : Finset (Fin n × Fin n)) :
    (T ∈ (pairs n).powerset ∧ S ⊆ avoiding k T) ↔ T ∈ (U k S).powerset := by
  rw [mem_powerset, mem_powerset]
  constructor
  · rintro ⟨hT, hS⟩ ab hab
    unfold U
    rw [mem_filter]
    exact ⟨hT hab, fun p hp => (mem_avoiding T p).mp (hS hp) ab hab⟩
  · intro hT
    exact ⟨fun ab hab => (mem_filter.mp (hT hab)).1,
      fun p hp => (mem_avoiding T p).mpr fun ab hab => (mem_filter.mp (hT hab)).2 p hp⟩

open Classical in
lemma choose_eq {n k r : ℕ} (T : Finset (Fin n × Fin n)) :
    ((avoiding k T).card.choose r : ℤ) =
      ∑ S ∈ powersetCard r (univ : Finset (Equiv.Perm (Fin n))),
        if S ⊆ avoiding k T then (1 : ℤ) else 0 := by
  rw [← Finset.card_powersetCard r (avoiding k T)]
  have h : powersetCard r (avoiding k T) =
      (powersetCard r (univ : Finset (Equiv.Perm (Fin n)))).filter
        (fun S => S ⊆ avoiding k T) := by
    ext S
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto
  rw [h, Finset.card_filter]
  push_cast
  rfl

open Classical in
lemma count_eq (n k r : ℕ) : coverCount n k r =
    (((powersetCard r (univ : Finset (Equiv.Perm (Fin n)))).filter
      (fun S => covers k S)).card : ℤ) := by
  unfold coverCount
  simp_rw [choose_eq, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro S _
  have h1 : ∑ T ∈ (pairs n).powerset,
      (-1 : ℤ) ^ T.card * (if S ⊆ avoiding k T then (1 : ℤ) else 0)
      = ∑ T ∈ (U k S).powerset, (-1 : ℤ) ^ T.card := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T
    rw [mem_filter]
    exact sub_iff S T
  rw [h1, Finset.sum_powerset_neg_one_pow_card]
  have h2 : U k S = ∅ ↔ covers k S := by
    unfold U covers
    rw [Finset.filter_eq_empty_iff]
    constructor
    · intro h ab hab
      have := h hab
      push_neg at this
      exact this
    · intro h ab hab
      push_neg
      exact h ab hab
  by_cases hc : covers k S
  · rw [if_pos (h2.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (h2.mp h)), if_neg hc]

end OMA.Aux421897

open OMA.Aux421897 OMA.S_mo_421897 Finset in
open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_421897.main := by
  intro n k r
  rw [count_eq, Int.natCast_pos, Finset.card_pos]
  constructor
  · rintro ⟨S, hS⟩
    rw [mem_filter, mem_powersetCard] at hS
    exact ⟨S, hS.1.2, hS.2⟩
  · rintro ⟨S, hS, hc⟩
    exact ⟨S, by rw [mem_filter, mem_powersetCard]; exact ⟨⟨subset_univ _, hS⟩, hc⟩⟩
