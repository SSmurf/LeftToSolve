import OMAStatements.S_mo_361580
import Mathlib

open OMA.S_mo_361580 in
theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  constructor
  · intro hφ
    refine ⟨MonoidHom.mk' (fun g => ⟨fun x => φ g (g⁻¹ • x), g⟩) ?_, fun g => rfl, fun g x => ?_⟩
    · intro g k
      refine SemidirectProduct.ext ?_ rfl
      funext x
      rw [SemidirectProduct.mul_left]
      change φ (g * k) ((g * k)⁻¹ • x) = φ g (g⁻¹ • x) * φ k (k⁻¹ • g⁻¹ • x)
      rw [hφ, mul_inv_rev, mul_smul, smul_inv_smul]
    · change φ g (g⁻¹ • g • x) = φ g x
      rw [inv_smul_smul]
  · rintro ⟨s, hr, hl⟩ g k x
    rw [← hl (g * k) x, map_mul, SemidirectProduct.mul_left]
    change (s g).left ((g * k) • x) * (s k).left ((s g).right⁻¹ • (g * k) • x) = _
    rw [hr g, mul_smul, inv_smul_smul, hl, hl]
