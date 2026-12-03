import OMAStatements.S_mo_34741
import Mathlib

namespace OMA.Aux34741

abbrev A2 := Unit ⊕ Unit
abbrev P := WithTop A2

lemma anti (s s' : A2) (h : s ≤ s') : s = s' := by
  rcases s with ⟨⟩ | ⟨⟩ <;> rcases s' with ⟨⟩ | ⟨⟩
  · rfl
  · exact absurd h Sum.not_inl_le_inr
  · exact absurd h Sum.not_inr_le_inl
  · rfl

lemma le_coe (w : P) (s : A2) (h : w ≤ (s : P)) : w = s := by
  induction w using WithTop.recTopCoe with
  | top => exact absurd h (WithTop.not_top_le_coe s)
  | coe s' => rw [anti s' s (WithTop.coe_le_coe.mp h)]

lemma disj (s s' : A2) (hne : s ≠ s') :
    LowerSet.Iic (s : P) ⊓ LowerSet.Iic (s' : P) = ⊥ := by
  ext w
  constructor
  · intro hw
    rw [SetLike.mem_coe, LowerSet.mem_inf_iff, LowerSet.mem_Iic_iff, LowerSet.mem_Iic_iff] at hw
    have h1 := le_coe w s hw.1
    have h2 := le_coe w s' hw.2
    rw [h1] at h2
    exact absurd (WithTop.coe_injective h2) hne
  · intro hw
    rw [SetLike.mem_coe] at hw
    exact absurd hw LowerSet.notMem_bot

lemma no_top (s : A2) (h : (⊤ : P) ∈ (LowerSet.Iic (s : P))ᶜ) : False := by
  have hx : (s : P) ∈ (LowerSet.Iic (s : P))ᶜ := (LowerSet.Iic (s : P))ᶜ.lower le_top h
  have h2 : (s : P) ∈ LowerSet.Iic (s : P) ⊓ (LowerSet.Iic (s : P))ᶜ :=
    LowerSet.mem_inf_iff.mpr ⟨LowerSet.mem_Iic_iff.mpr le_rfl, hx⟩
  rw [inf_compl_eq_bot] at h2
  exact LowerSet.notMem_bot h2

end OMA.Aux34741

open OMA.Aux34741 in
theorem OMA.solution : type_of% @OMA.S_mo_34741.main := by
  intro h
  have key := h (LowerSet P) (LowerSet.Iic ((Sum.inl () : A2) : P))
    (LowerSet.Iic ((Sum.inr () : A2) : P))
  rw [himp_eq_top_iff, disj _ _ (by simp), compl_bot, top_le_iff] at key
  have ht : (⊤ : P) ∈ (LowerSet.Iic ((Sum.inl () : A2) : P))ᶜ ⊔
      (LowerSet.Iic ((Sum.inr () : A2) : P))ᶜ := by
    rw [key]
    exact LowerSet.mem_top
  rw [LowerSet.mem_sup_iff] at ht
  rcases ht with ht | ht
  · exact no_top _ ht
  · exact no_top _ ht
