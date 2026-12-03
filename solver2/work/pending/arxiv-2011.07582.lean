import OMAStatements.S_arxiv_2011_07582
import Mathlib

namespace OMA.Aux201107582
open OMA.S_arxiv_2011_07582

lemma inner {n M : ℕ} (y : Fin M) (S : Finset (Fin n)) :
    (Finset.univ.filter fun f : Fin n → Fin M => fiber f y = S).card = (M - 1) ^ (n - S.card) := by
  classical
  have h : (Finset.univ.filter fun f : Fin n → Fin M => fiber f y = S)
      = Fintype.piFinset (fun i => if i ∈ S then ({y} : Finset (Fin M)) else Finset.univ.erase y) := by
    have hmem : ∀ (f : Fin n → Fin M) (i : Fin n), i ∈ fiber f y ↔ f i = y := by
      intro f i; simp [fiber]
    ext f
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hf i
      have hi := hmem f i
      rw [hf] at hi
      by_cases hi' : i ∈ S
      · rw [if_pos hi']; simpa using hi.mp hi'
      · rw [if_neg hi']; simpa using fun h => hi' (hi.mpr h)
    · intro hf
      ext i
      rw [hmem]
      have := hf i
      by_cases hi : i ∈ S
      · rw [if_pos hi] at this; simpa [hi] using this
      · rw [if_neg hi] at this; simpa [hi] using this
  rw [h, Fintype.card_piFinset]
  have : ∀ i : Fin n, (if i ∈ S then ({y} : Finset (Fin M)) else Finset.univ.erase y).card
      = if i ∈ S then 1 else (M - 1) := by
    intro i; split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite]
  simp [Finset.filter_not, Finset.card_sdiff]

lemma key {n M : ℕ} (k : ℕ) (y : Fin M) :
    (Finset.univ.filter fun f : Fin n → Fin M => (fiber f y).card = k).card
      = n.choose k * (M - 1) ^ (n - k) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => fiber f y)
    (t := Finset.powersetCard k (Finset.univ : Finset (Fin n)))]
  · have : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter fun f : Fin n → Fin M => (fiber f y).card = k).filter
          fun f => fiber f y = S).card = (M - 1) ^ (n - k) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [← hS.2, ← inner y S]
      congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨by rw [h], h⟩
    rw [Finset.sum_congr rfl this]
    simp
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simp [Finset.mem_powersetCard, hf]

end OMA.Aux201107582

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_07582.main := by
  intro n M k s hs
  have hM : 0 < M := by
    obtain ⟨y, _⟩ := hs; exact y.pos
  have hsum : (∑ f : Fin n → Fin M, OMA.S_arxiv_2011_07582.observed f s k)
      = s.card * (n.choose k * (M - 1) ^ (n - k)) := by
    simp only [OMA.S_arxiv_2011_07582.observed, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [← Finset.card_filter]
    rw [Finset.sum_congr rfl (fun y _ => OMA.Aux201107582.key k y)]
    simp
  rw [hsum]
  have hs' : (s.card : ℚ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast
  field_simp
