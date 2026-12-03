import OMAStatements.S_mo_359368
import Mathlib

namespace OMA.Aux359368

open OMA.S_mo_359368

lemma gc1 (R : Type) [CommRing R] : GaloisConnection (differences (R := R)) onePlus := by
  intro S I
  unfold differences
  rw [Ideal.span_le]
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h hx

end OMA.Aux359368

open OMA.Aux359368 OMA.S_mo_359368 in
theorem OMA.solution : type_of% @OMA.S_mo_359368.main := by
  refine ⟨fun R _ => ⟨gc1 R, Submonoid.gc_saturation R⟩, ?_, ?_⟩
  · intro hgc
    have h : differences ((onePlus (⊥ : Ideal ℤ)).saturation).toSubmonoid ≤ ⊥ :=
      (hgc ((onePlus (⊥ : Ideal ℤ)).saturation) ⊥).2 le_rfl
    have hm : (-1 : ℤ) ∈ (onePlus (⊥ : Ideal ℤ)).saturation := by
      rw [Submonoid.mem_saturation_iff]
      refine ⟨-1, ?_⟩
      change (-1 : ℤ) * -1 - 1 ∈ (⊥ : Ideal ℤ)
      simp
    have h2 : ((-1 : ℤ) - 1) ∈ differences ((onePlus (⊥ : Ideal ℤ)).saturation).toSubmonoid :=
      Ideal.subset_span ⟨-1, hm, rfl⟩
    have h3 := h h2
    rw [Ideal.mem_bot] at h3
    norm_num at h3
  · intro hgc
    have h : (onePlus (differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid)).saturation ≤ ⊥ :=
      (hgc (differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid) ⊥).2 le_rfl
    have hneg : (-1 : ℤ) ∈ (⊥ : SaturatedSubmonoid ℤ) :=
      SaturatedSubmonoid.mem_bot_iff.2 isUnit_one.neg
    have h2 : ((-1 : ℤ) - 1) ∈ differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid :=
      Ideal.subset_span ⟨-1, hneg, rfl⟩
    have h3 : (3 : ℤ) ∈ onePlus (differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid) := by
      change (3 : ℤ) - 1 ∈ differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid
      have h2' := neg_mem h2
      norm_num at h2' ⊢
      exact h2'
    have h4 : (3 : ℤ) ∈ (⊥ : SaturatedSubmonoid ℤ) :=
      h (Submonoid.le_toSubmonoid_saturation h3)
    rw [SaturatedSubmonoid.mem_bot_iff, Int.isUnit_iff] at h4
    omega
