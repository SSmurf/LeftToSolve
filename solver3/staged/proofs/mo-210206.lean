import OMAStatements.S_mo_210206
import Mathlib

open OMA.S_mo_210206 in
theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  constructor
  · intro d V _ _ b
    exact ⟨b.constr ℝ (fun _ => 1), fun i => by simp⟩
  · intro V _ _ r hr
    have hv : ∃ v, r v ≠ 0 := by
      by_contra h
      push Not at h
      exact hr (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hv
    refine ⟨(r v)⁻¹ • v, by simp [hv], fun x => ?_⟩
    have hw : r ((r v)⁻¹ • v) = 1 := by simp [hv]
    refine ⟨⟨x - r x • ((r v)⁻¹ • v), ?_⟩, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
    · simp
    · rintro ⟨z, hz⟩ hx
      apply Subtype.ext
      show z = x - r x • ((r v)⁻¹ • v)
      rw [eq_sub_iff_add_eq]
      exact hx.symm
