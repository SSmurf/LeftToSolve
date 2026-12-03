import OMAStatements.S_arxiv_2401_13143

open OMA.S_arxiv_2401_13143

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_13143.main := by
  intro N n x
  classical
  have key : ∀ A B : Finset (Fin N), Resilient x B →
      intersectionSubspace x A = intersectionSubspace x B → A ⊆ B := by
    intro A B hB hAB j hjA
    by_contra hjB
    have hnot := hB j hjB
    set K := Submodule.span ℝ (x '' (B : Set (Fin N))) with hK
    have h2 : x j ∉ Kᗮᗮ := by rwa [Submodule.orthogonal_orthogonal]
    rw [Submodule.mem_orthogonal] at h2
    obtain ⟨v, hv, hne⟩ : ∃ v ∈ Kᗮ, inner ℝ v (x j) ≠ 0 := by
      by_contra hc
      apply h2
      intro u hu
      by_contra h
      exact hc ⟨u, hu, h⟩
    have hvB : v ∈ intersectionSubspace x B := by
      unfold intersectionSubspace
      simp only [Submodule.mem_iInf]
      intro i hi
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hxi : x i ∈ K := Submodule.subset_span ⟨i, hi, rfl⟩
      exact (Submodule.mem_orthogonal K v).1 hv (x i) hxi
    rw [← hAB] at hvB
    unfold intersectionSubspace at hvB
    simp only [Submodule.mem_iInf] at hvB
    have h3 := hvB j hjA
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h3
    exact hne (inner_eq_zero_symm.1 h3)
  apply Set.ncard_le_ncard_of_injOn (intersectionSubspace x)
  · intro I _
    exact ⟨I, rfl⟩
  · intro I hI I' hI' hEq
    exact Finset.Subset.antisymm (key I I' hI' hEq) (key I' I hI hEq.symm)
