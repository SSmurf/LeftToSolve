import OMAStatements.S_mo_176179
import Mathlib

namespace OMA.Aux176179

lemma hom_card_pow (p k : ℕ) [Fact p.Prime] (K : Type) [Group K]
    [Finite (K →* Multiplicative (ZMod (p ^ k)))] :
    ∃ n, Nat.card (K →* Multiplicative (ZMod (p ^ k))) = p ^ n := by
  have hc : Nat.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hP : IsPGroup p (K →* Multiplicative (ZMod (p ^ k))) := by
    intro φ
    refine ⟨k, MonoidHom.ext fun x => ?_⟩
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    have h := pow_card_eq_one' (G := Multiplicative (ZMod (p ^ k))) (x := φ x)
    rw [hc] at h
    exact h
  exact hP.exists_card_eq

lemma card_hom_prod (K G H : Type) [Group K] [Group G] [Group H] :
    Nat.card (K →* G × H) = Nat.card (K →* G) * Nat.card (K →* H) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun φ => ((MonoidHom.fst G H).comp φ, (MonoidHom.snd G H).comp φ)
      invFun := fun ab => ab.1.prod ab.2
      left_inv := fun φ => by ext x <;> rfl
      right_inv := fun ab => by ext x <;> rfl }

end OMA.Aux176179

open OMA.S_mo_176179 OMA.Aux176179 in
theorem OMA.solution : type_of% @OMA.S_mo_176179.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro f ⟨f₁, f₂, ⟨K₁, iK₁, h₁⟩, ⟨K₂, iK₂, h₂⟩, hf⟩ p k hp hk
    obtain ⟨hF1, e1⟩ := h₁ (Multiplicative (ZMod (p ^ k)))
    obtain ⟨hF2, e2⟩ := h₂ (Multiplicative (ZMod (p ^ k)))
    obtain ⟨n1, hn1⟩ := hom_card_pow p k K₁
    obtain ⟨n2, hn2⟩ := hom_card_pow p k K₂
    have h := hf (Multiplicative (ZMod (p ^ k)))
    rw [e1, e2, hn1, hn2] at h
    have hdvd : f (Multiplicative (ZMod (p ^ k))) ∣ p ^ n1 := Dvd.intro _ h
    obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    exact ⟨l, hl⟩
  · rintro f ⟨K, iK, h⟩ G H _ _ _ _ i hi
    obtain ⟨hFG, eG⟩ := h G
    obtain ⟨hFH, eH⟩ := h H
    rw [eG, eH]
    refine Nat.card_le_card_of_injective (fun φ : K →* G => i.comp φ) ?_
    intro φ ψ hφψ
    refine MonoidHom.ext fun x => hi ?_
    exact congrArg (fun χ : K →* H => χ x) hφψ
  · rintro f ⟨f₁, f₂, ⟨K₁, iK₁, h₁⟩, ⟨K₂, iK₂, h₂⟩, hf⟩ G H _ _ _ _
    obtain ⟨-, a1⟩ := h₁ (G × H)
    obtain ⟨-, a2⟩ := h₂ (G × H)
    obtain ⟨-, b1⟩ := h₁ G
    obtain ⟨hb2F, b2⟩ := h₂ G
    obtain ⟨-, c1⟩ := h₁ H
    obtain ⟨hc2F, c2⟩ := h₂ H
    have hGH := hf (G × H)
    have hG := hf G
    have hH := hf H
    rw [a1, a2, card_hom_prod] at hGH
    rw [card_hom_prod, ← b1, ← c1, ← hG, ← hH, ← b2, ← c2] at hGH
    have hpos1 : 0 < f₂ G := by rw [b2]; exact Nat.card_pos
    have hpos2 : 0 < f₂ H := by rw [c2]; exact Nat.card_pos
    have e : f (G × H) * (f₂ G * f₂ H) = f G * f H * (f₂ G * f₂ H) := by
      rw [hGH]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos1 hpos2) e
