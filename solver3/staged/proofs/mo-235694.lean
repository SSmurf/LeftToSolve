import OMAStatements.S_mo_235694
import Mathlib

namespace OMA.S_mo_235694.Proof

/-- The topology of upward closed sets on the integers, written multiplicatively. -/
abbrev τ : TopologicalSpace (Multiplicative ℤ) where
  IsOpen U := ∀ a ∈ U, ∀ b : Multiplicative ℤ,
    Multiplicative.toAdd a ≤ Multiplicative.toAdd b → b ∈ U
  isOpen_univ := by intros; trivial
  isOpen_inter := by
    intro s t hs ht a ha b hb
    exact ⟨hs a ha.1 b hb, ht a ha.2 b hb⟩
  isOpen_sUnion := by
    rintro S hS a ⟨t, ht, hat⟩ b hb
    exact ⟨t, ht, hS t ht a hat b hb⟩

end OMA.S_mo_235694.Proof

open OMA.S_mo_235694.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235694.main) := by
  intro h
  have h1 := (@h (Multiplicative ℤ) inferInstance τ).1
  have hl : ∀ g : Multiplicative ℤ, @Continuous _ _ τ τ fun x => g * x := by
    intro g
    refine @Continuous.mk _ _ τ τ _ ?_
    intro U hU a ha b hb
    refine hU (g * a) ha (g * b) ?_
    simp only [toAdd_mul]
    omega
  have hr : ∀ g : Multiplicative ℤ, @Continuous _ _ τ τ fun x => x * g := by
    intro g
    refine @Continuous.mk _ _ τ τ _ ?_
    intro U hU a ha b hb
    refine hU (a * g) ha (b * g) ?_
    simp only [toAdd_mul]
    omega
  have hinv := h1 hl hr
  have hopen : @IsOpen _ τ {x : Multiplicative ℤ | 0 ≤ Multiplicative.toAdd x} := by
    intro a ha b hb
    exact le_trans ha hb
  have h2 := (@Continuous.isOpen_preimage _ _ τ τ _ hinv) _ hopen
  have h3 := h2 1 (by simp) (Multiplicative.ofAdd 1) (by simp)
  simp at h3
