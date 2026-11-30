import OMAStatements.S_mo_149701
import Mathlib

namespace OMA.Aux149701

lemma lift_inj {R C D E : Type} [Ring R] [AddCommGroup C] [Module R C] [AddCommGroup D]
    [Module R D] [AddCommGroup E] [Module R E] (k : D →ₗ[R] E) (hk : Function.Injective k)
    (φ : C →ₗ[R] E) (hφ : ∀ c, φ c ∈ LinearMap.range k) : ∃ σ : C →ₗ[R] D, k.comp σ = φ := by
  refine ⟨(LinearEquiv.ofInjective k hk).symm.toLinearMap.comp
    (φ.codRestrict (LinearMap.range k) hφ), ?_⟩
  ext c
  simp

end OMA.Aux149701

open OMA.Aux149701 in
theorem OMA.solution : type_of% @OMA.S_mo_149701.main := by
  intro R A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ _ f g k h γ β α hf hfg hk hkh hβf hhβ
  have gf : ∀ a, g (f a) = 0 := fun a => (hfg (f a)).2 ⟨a, rfl⟩
  have hkz : ∀ d, h (k d) = 0 := fun d => (hkh (k d)).2 ⟨d, rfl⟩
  have e1 : ∀ a, β (f a) = k (γ a) := fun a => LinearMap.congr_fun hβf a
  have e2 : ∀ b, h (β b) = α (g b) := fun b => LinearMap.congr_fun hhβ b
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    have gs : ∀ c, g (s c) = c := fun c => LinearMap.congr_fun hs c
    have ht' : ∀ x, h (t x) = x := fun x => LinearMap.congr_fun ht x
    have hst' : ∀ c, β (s c) = t (α c) := fun c => LinearMap.congr_fun hst c
    refine ⟨⟨s, t, hs, ht⟩, ?_⟩
    intro s₀ t₀ hs₀ ht₀
    have gs₀ : ∀ c, g (s₀ c) = c := fun c => LinearMap.congr_fun hs₀ c
    have ht₀' : ∀ x, h (t₀ x) = x := fun x => LinearMap.congr_fun ht₀ x
    obtain ⟨σ, hσ⟩ := lift_inj k hk (β.comp s₀ - t₀.comp α) (by
      intro c
      apply LinearMap.mem_range.2
      apply (hkh _).1
      simp [e2, gs₀, ht₀'])
    obtain ⟨u, hu⟩ := lift_inj f hf (s - s₀) (by
      intro c
      apply LinearMap.mem_range.2
      apply (hfg _).1
      simp [gs, gs₀])
    obtain ⟨v, hv⟩ := lift_inj k hk (t - t₀) (by
      intro x
      apply LinearMap.mem_range.2
      apply (hkh _).1
      simp [ht', ht₀'])
    refine ⟨σ, hσ, u, v, ?_⟩
    ext c
    apply hk
    have h1 := LinearMap.congr_fun hσ c
    have h2 := LinearMap.congr_fun hu c
    have h3 := LinearMap.congr_fun hv (α c)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_add]
      at h1 h2 h3 ⊢
    rw [← e1, h2, h1, h3, map_sub, hst']
    abel
  · rintro ⟨⟨s₀, t₀, hs₀, ht₀⟩, hall⟩
    obtain ⟨σ, hσ, u, v, huv⟩ := hall s₀ t₀ hs₀ ht₀
    have gs₀ : ∀ c, g (s₀ c) = c := fun c => LinearMap.congr_fun hs₀ c
    have ht₀' : ∀ x, h (t₀ x) = x := fun x => LinearMap.congr_fun ht₀ x
    refine ⟨s₀ + f.comp u, t₀ + k.comp v, ?_, ?_, ?_⟩
    · ext c
      simp [gf, gs₀]
    · ext x
      simp [hkz, ht₀']
    · ext c
      have h1 := LinearMap.congr_fun hσ c
      have h2 := LinearMap.congr_fun huv c
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_add]
        at h1 h2 ⊢
      rw [e1, ← h2, map_add, h1]
      abel
