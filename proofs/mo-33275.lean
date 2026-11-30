import OMAStatements.S_mo_33275
import Mathlib

open Submodule Set InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_33275.main := by
  intro 𝕜 _ m a b U V hU _ R Q W
  have hUR : ∀ i j, inner 𝕜 (U i) (R j) = 0 := by
    intro i j
    have hite : ∀ k, inner 𝕜 (U i) (U k) = if i = k then (1:𝕜) else 0 :=
      fun k => (orthonormal_iff_ite.1 hU) i k
    simp only [R, inner_sub_right, inner_sum, inner_smul_right, hite]
    simp
  have hQspan : ∀ j, Q j ∈ span 𝕜 (range R) := by
    intro j
    have h1 : gramSchmidt 𝕜 R j ∈ span 𝕜 (R '' Set.Iic j) := gramSchmidt_mem_span 𝕜 R le_rfl
    exact Submodule.smul_mem _ _ (span_mono (image_subset_range _ _) h1)
  have hUQ : ∀ i j, inner 𝕜 (U i) (Q j) = 0 := by
    intro i j
    have hle : span 𝕜 (range R) ≤ LinearMap.ker (innerₛₗ 𝕜 (U i)) := by
      rw [span_le]
      rintro _ ⟨k, rfl⟩
      exact LinearMap.mem_ker.2 (hUR i k)
    exact LinearMap.mem_ker.1 (hle (hQspan j))
  constructor
  · constructor
    · rintro (i | j)
      · exact hU.1 i
      · exact gramSchmidtNormed_unit_length' j.2
    · rintro (i | j) (i' | j') h
      · exact hU.2 (fun e => h (congrArg Sum.inl e))
      · exact hUQ i j'.1
      · exact inner_eq_zero_symm.1 (hUQ i' j.1)
      · exact (gramSchmidtNormed_orthonormal' R).2 (fun e => h (congrArg Sum.inr e))
  · apply le_antisymm
    · rw [span_le]
      rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact subset_span (Or.inl ⟨i, rfl⟩)
      · have hRle : span 𝕜 (range R) ≤ span 𝕜 (range U ∪ range V) := by
          rw [span_le]
          rintro _ ⟨k, rfl⟩
          exact Submodule.sub_mem _ (subset_span (Or.inr ⟨k, rfl⟩))
            (Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (subset_span (Or.inl ⟨i, rfl⟩)))
        exact hRle (hQspan j.1)
    · rw [span_le]
      rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact subset_span (Or.inl ⟨i, rfl⟩)
      · have hQW : span 𝕜 (range Q) ≤ span 𝕜 (range U ∪ range W) := by
          rw [span_le]
          rintro _ ⟨k, rfl⟩
          by_cases hk : Q k = 0
          · rw [hk]; exact Submodule.zero_mem _
          · exact subset_span (Or.inr ⟨⟨k, hk⟩, rfl⟩)
        have hRj : R j ∈ span 𝕜 (range Q) := by
          rw [show span 𝕜 (range Q) = span 𝕜 (range R) from
            (span_gramSchmidtNormed_range R).trans (span_gramSchmidt 𝕜 R)]
          exact subset_span ⟨j, rfl⟩
        have hVj : V j = R j + ∑ i, inner 𝕜 (U i) (V j) • U i := by simp [R]
        rw [hVj]
        exact Submodule.add_mem _ (hQW hRj)
          (Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (subset_span (Or.inl ⟨i, rfl⟩)))
