import OMAStatements.S_mo_256795
import Mathlib

namespace OMA.Aux256795

abbrev A3 := Unit ⊕ Unit ⊕ Unit
abbrev P := WithTop A3

lemma anti (s s' : A3) (h : s ≤ s') : s = s' := by
  rcases s with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rcases s' with ⟨⟩ | ⟨⟩ | ⟨⟩
  · rfl
  · exact absurd h Sum.not_inl_le_inr
  · exact absurd h Sum.not_inl_le_inr
  · exact absurd h Sum.not_inr_le_inl
  · rfl
  · exact absurd (Sum.inr_le_inr_iff.mp h) Sum.not_inl_le_inr
  · exact absurd h Sum.not_inr_le_inl
  · exact absurd (Sum.inr_le_inr_iff.mp h) Sum.not_inr_le_inl
  · rfl

lemma le_coe (w : P) (s : A3) (h : w ≤ (s : P)) : w = s := by
  induction w using WithTop.recTopCoe with
  | top => exact absurd h (WithTop.not_top_le_coe s)
  | coe s' => rw [anti s' s (WithTop.coe_le_coe.mp h)]

lemma disj (s s' : A3) (hne : s ≠ s') :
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

lemma not_mem_compl (s : A3) (w : P) (hw : (s : P) ≤ w) (h : w ∈ (LowerSet.Iic (s : P))ᶜ) :
    False := by
  have hx : (s : P) ∈ (LowerSet.Iic (s : P))ᶜ := (LowerSet.Iic (s : P))ᶜ.lower hw h
  have h2 : (s : P) ∈ LowerSet.Iic (s : P) ⊓ (LowerSet.Iic (s : P))ᶜ :=
    LowerSet.mem_inf_iff.mpr ⟨LowerSet.mem_Iic_iff.mpr le_rfl, hx⟩
  rw [inf_compl_eq_bot] at h2
  exact LowerSet.notMem_bot h2

lemma mem_compl (s s' : A3) (hne : s ≠ s') : (s : P) ∈ (LowerSet.Iic (s' : P))ᶜ := by
  have h : LowerSet.Iic (s : P) ≤ (LowerSet.Iic (s' : P))ᶜ :=
    le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (disj s s' hne))
  exact h (LowerSet.mem_Iic_iff.mpr le_rfl)

lemma final (s s' z : A3) (hsz : s ≠ z) (hss : s ≠ s')
    (ht : (⊤ : P) ∈ (LowerSet.Iic (z : P))ᶜ ⇨ LowerSet.Iic (s' : P)) : False := by
  have h1 : (s : P) ∈ (LowerSet.Iic (z : P))ᶜ ⇨ LowerSet.Iic (s' : P) :=
    ((LowerSet.Iic (z : P))ᶜ ⇨ LowerSet.Iic (s' : P)).lower le_top ht
  have h2 : (s : P) ∈ ((LowerSet.Iic (z : P))ᶜ ⇨ LowerSet.Iic (s' : P)) ⊓
      (LowerSet.Iic (z : P))ᶜ := LowerSet.mem_inf_iff.mpr ⟨h1, mem_compl s z hsz⟩
  have h3le : ((LowerSet.Iic (z : P))ᶜ ⇨ LowerSet.Iic (s' : P)) ⊓ (LowerSet.Iic (z : P))ᶜ ≤
      LowerSet.Iic (s' : P) := himp_inf_le
  have h3 : (s : P) ∈ LowerSet.Iic (s' : P) := h3le h2
  exact hss (WithTop.coe_injective (le_coe _ _ (LowerSet.mem_Iic_iff.mp h3)))

end OMA.Aux256795

open OMA.Aux256795 in
theorem OMA.solution : type_of% @OMA.S_mo_256795.main := by
  intro h
  have key := h (LowerSet P) (LowerSet.Iic ((Sum.inr (Sum.inr ()) : A3) : P))
    (LowerSet.Iic ((Sum.inl () : A3) : P)) (LowerSet.Iic ((Sum.inr (Sum.inl ()) : A3) : P))
  rw [himp_eq_top_iff] at key
  have h1 : (LowerSet.Iic ((Sum.inr (Sum.inr ()) : A3) : P))ᶜ ≤
      LowerSet.Iic ((Sum.inl () : A3) : P) ⊔ LowerSet.Iic ((Sum.inr (Sum.inl ()) : A3) : P) := by
    intro w hw
    rw [SetLike.mem_coe] at hw
    rw [SetLike.mem_coe, LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff, LowerSet.mem_Iic_iff]
    induction w using WithTop.recTopCoe with
    | top => exact (not_mem_compl _ _ le_top hw).elim
    | coe s =>
      rcases s with ⟨⟩ | ⟨⟩ | ⟨⟩
      · left; exact le_rfl
      · right; exact le_rfl
      · exact (not_mem_compl _ _ le_rfl hw).elim
  rw [himp_eq_top_iff.mpr h1, top_le_iff] at key
  have ht : (⊤ : P) ∈ ((LowerSet.Iic ((Sum.inr (Sum.inr ()) : A3) : P))ᶜ ⇨
      LowerSet.Iic ((Sum.inl () : A3) : P)) ⊔
      ((LowerSet.Iic ((Sum.inr (Sum.inr ()) : A3) : P))ᶜ ⇨
      LowerSet.Iic ((Sum.inr (Sum.inl ()) : A3) : P)) := by
    rw [key]
    exact LowerSet.mem_top
  rw [LowerSet.mem_sup_iff] at ht
  rcases ht with ht | ht
  · exact final (Sum.inr (Sum.inl ())) (Sum.inl ()) (Sum.inr (Sum.inr ())) (by simp) (by simp) ht
  · exact final (Sum.inl ()) (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr ())) (by simp) (by simp) ht
