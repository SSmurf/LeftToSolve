import OMAStatements.S_mo_198269
import Mathlib

namespace OMA.S_mo_198269.Proof

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma kerle (φ ψ : X →L[𝕜] 𝕜) (hψ : ψ ≠ 0)
    (h : LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) ≤ LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜)) :
    LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜) ≤ LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) := by
  obtain ⟨x0, hx0⟩ : ∃ x0, ψ x0 ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hψ (ContinuousLinearMap.ext fun x => by simpa using hno x)
  have hφx0 : φ x0 ≠ 0 := fun h0 => hx0 (LinearMap.mem_ker.1 (h (LinearMap.mem_ker.2 h0)))
  intro w hw
  have hw' : ψ w = 0 := LinearMap.mem_ker.1 hw
  have hy : φ (w - (φ w / φ x0) • x0) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have hy' : ψ (w - (φ w / φ x0) • x0) = 0 := LinearMap.mem_ker.1 (h (LinearMap.mem_ker.2 hy))
  simp only [map_sub, map_smul, smul_eq_mul, hw', zero_sub, neg_eq_zero, mul_eq_zero,
    div_eq_zero_iff] at hy'
  rcases hy' with (h1 | h1) | h1
  · exact LinearMap.mem_ker.2 h1
  · exact absurd h1 hφx0
  · exact absurd h1 hx0

lemma into (β : X →L[𝕜] 𝕜) (u w x : X) (hβw : β w = 0) (hβu : β u ≠ 0) :
    β (x + β x • ((β u)⁻¹ • (w - u))) = 0 := by
  simp only [map_add, map_smul, map_sub, smul_eq_mul, hβw, zero_sub]
  field_simp
  ring

lemma round (α β : X →L[𝕜] 𝕜) (u w x : X) (hαu : α u = 0) (hβu : β u ≠ 0) (hαw : α w ≠ 0)
    (hx : α x = 0) :
    (x + β x • ((β u)⁻¹ • (w - u)))
      + α (x + β x • ((β u)⁻¹ • (w - u))) • ((α w)⁻¹ • (u - w)) = x := by
  have h1 : α (x + β x • ((β u)⁻¹ • (w - u))) = β x * (β u)⁻¹ * α w := by
    simp only [map_add, map_smul, map_sub, smul_eq_mul, hx, hαu]
    ring
  rw [h1]
  have h2 : (β x * (β u)⁻¹ * α w) • ((α w)⁻¹ • (u - w)) = (β x * (β u)⁻¹) • (u - w) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [h2]
  module

end OMA.S_mo_198269.Proof

open OMA.S_mo_198269.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_198269.main := by
  intro 𝕜 _ X _ _ _ φ ψ hφ _ hψ _
  by_cases h1 : LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) ≤ LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜)
  · exact ⟨ContinuousLinearEquiv.ofEq _ _ (le_antisymm h1 (kerle φ ψ hψ h1))⟩
  by_cases h2 : LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜) ≤ LinearMap.ker (φ : X →ₗ[𝕜] 𝕜)
  · exact ⟨ContinuousLinearEquiv.ofEq _ _ (le_antisymm (kerle ψ φ hφ h2) h2)⟩
  obtain ⟨u, hu, hu'⟩ := SetLike.not_le_iff_exists.1 h1
  obtain ⟨w, hw, hw'⟩ := SetLike.not_le_iff_exists.1 h2
  have hφu : φ u = 0 := LinearMap.mem_ker.1 hu
  have hψw : ψ w = 0 := LinearMap.mem_ker.1 hw
  have hψu : ψ u ≠ 0 := fun h => hu' (LinearMap.mem_ker.2 h)
  have hφw : φ w ≠ 0 := fun h => hw' (LinearMap.mem_ker.2 h)
  let T : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X + ψ.smulRight ((ψ u)⁻¹ • (w - u))
  let S : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X + φ.smulRight ((φ w)⁻¹ • (u - w))
  have hT : ∀ x, T x = x + ψ x • ((ψ u)⁻¹ • (w - u)) := fun x => rfl
  have hS : ∀ y, S y = y + φ y • ((φ w)⁻¹ • (u - w)) := fun y => rfl
  let T' : LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) →L[𝕜] LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜) :=
    (T.comp (Submodule.subtypeL _)).codRestrict _ (fun x => by
      rw [LinearMap.mem_ker]
      show ψ (T x.1) = 0
      rw [hT]
      exact into ψ u w x.1 hψw hψu)
  let S' : LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜) →L[𝕜] LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) :=
    (S.comp (Submodule.subtypeL _)).codRestrict _ (fun y => by
      rw [LinearMap.mem_ker]
      show φ (S y.1) = 0
      rw [hS]
      exact into φ w u y.1 hφu hφw)
  refine ⟨ContinuousLinearEquiv.equivOfInverse T' S' (fun x => Subtype.ext ?_)
    (fun y => Subtype.ext ?_)⟩
  · show S (T x.1) = x.1
    rw [hT, hS]
    exact round φ ψ u w x.1 hφu hψu hφw (LinearMap.mem_ker.1 x.2)
  · show T (S y.1) = y.1
    rw [hS, hT]
    exact round ψ φ w u y.1 hψw hφw hψu (LinearMap.mem_ker.1 y.2)
