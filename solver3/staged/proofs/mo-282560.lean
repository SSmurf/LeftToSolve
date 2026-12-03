import OMAStatements.S_mo_282560
import Mathlib

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_282560.main := by
  intro A _ _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨x0, y0, hxy⟩ C hC hpos
    have hcomm : ∀ a b : A, 0 ≤ a → 0 ≤ b → a * b = b * a := fun a b ha hb =>
      ((commute_iff_mul_nonneg ha hb).2 (by
        have := hpos _ (hC a b ha hb)
        rwa [LinearMap.mul'_apply] at this)).eq
    have step1 : ∀ b : A, 0 ≤ b → ∀ x : A, x * b = b * x := by
      intro b hb x
      have hx : x ∈ Submodule.span ℂ {a : A | 0 ≤ a} := by
        rw [CStarAlgebra.span_nonneg]; trivial
      induction hx using Submodule.span_induction with
      | mem a ha => exact hcomm a b ha hb
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul, mul_add, hu, hv]
      | smul c u _ hu => rw [smul_mul_assoc, mul_smul_comm, hu]
    have step2 : ∀ x y : A, x * y = y * x := by
      intro x y
      have hy : y ∈ Submodule.span ℂ {a : A | 0 ≤ a} := by
        rw [CStarAlgebra.span_nonneg]; trivial
      induction hy using Submodule.span_induction with
      | mem b hb => exact step1 b hb x
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul, mul_add, hu, hv]
      | smul c u _ hu => rw [smul_mul_assoc, mul_smul_comm, hu]
    exact hxy (step2 x0 y0)
  · intro hcomm t ht
    induction ht using AddSubmonoid.closure_induction with
    | mem t ht =>
      obtain ⟨a, b, ha, hb, rfl⟩ := ht
      rw [LinearMap.mul'_apply]
      exact (commute_iff_mul_nonneg ha hb).1 (hcomm a b)
    | zero => rw [map_zero]
    | add u v _ _ hu hv =>
      rw [map_add]
      exact add_nonneg hu hv
