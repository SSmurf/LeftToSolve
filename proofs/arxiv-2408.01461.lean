import OMAStatements.S_arxiv_2408_01461

open Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_01461.main := by
  intro X _ _ _ hB
  classical
  set e : X → (C(X, ℕ) → ℕ) := fun x f => f x with he
  have hind : ∀ V : Set X, IsClopen V → ∃ g : C(X, ℕ), ∀ y, (g y = 1 ↔ y ∈ V) := by
    intro V hV
    have hc : Continuous fun y : X => if y ∈ V then (1 : ℕ) else 0 := by
      apply continuous_if
      · intro a ha
        rw [Set.ofPred_mem_eq, hV.frontier_eq] at ha
        exact absurd ha (Set.notMem_empty a)
      · exact continuousOn_const
      · exact continuousOn_const
    refine ⟨⟨fun y => if y ∈ V then 1 else 0, hc⟩, fun y => ?_⟩
    show (if y ∈ V then 1 else 0) = 1 ↔ y ∈ V
    by_cases hy : y ∈ V <;> simp [hy]
  have hI : IsInducing e := by
    rw [isInducing_iff_nhds]
    intro x
    apply le_antisymm
    · exact ((continuous_pi fun g : C(X, ℕ) => g.continuous).tendsto x).le_comap
    · intro U hU
      obtain ⟨V, hVB, hxV, hVU⟩ := hB.mem_nhds_iff.mp hU
      obtain ⟨g, hg⟩ := hind V hVB
      rw [Filter.mem_comap]
      refine ⟨{ψ | ψ g = 1}, ?_, ?_⟩
      · apply IsOpen.mem_nhds
        · exact (continuous_apply g).isOpen_preimage _ (isOpen_discrete {1})
        · show g x = 1
          exact (hg x).mpr hxV
      · intro y hy
        exact hVU ((hg y).mp hy)
  have hclosed : IsClosed (Set.range e) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    rw [mem_closure_iff_nhds] at hφ
    have hfin : ∀ s : Finset C(X, ℕ), ∃ x : X, ∀ g ∈ s, g x = φ g := by
      intro s
      have hmem : (⋂ g ∈ s, {ψ : C(X, ℕ) → ℕ | ψ g = φ g}) ∈ 𝓝 φ := by
        rw [Filter.biInter_finset_mem]
        intro g _
        have ho : IsOpen ((fun ψ : C(X, ℕ) → ℕ => ψ g) ⁻¹' {φ g}) :=
          (continuous_apply g).isOpen_preimage _ (isOpen_discrete _)
        exact IsOpen.mem_nhds ho rfl
      obtain ⟨ψ, hψ1, x, rfl⟩ := hφ _ hmem
      refine ⟨x, fun g hg => ?_⟩
      exact Set.mem_iInter₂.mp hψ1 g hg
    by_contra hnot
    have hcov : ∀ x : X, ∃ g : C(X, ℕ), g x ≠ φ g := by
      intro x
      by_contra h
      push_neg at h
      exact hnot ⟨x, funext h⟩
    obtain ⟨r, hrc, hr⟩ := isLindelof_univ.elim_countable_subcover
      (fun g : C(X, ℕ) => {x | g x ≠ φ g})
      (fun g => g.continuous.isOpen_preimage _ (isOpen_discrete ({φ g}ᶜ)))
      (fun x _ => Set.mem_iUnion.mpr (hcov x))
    obtain ⟨x0, -⟩ := hfin ∅
    have hrne : r.Nonempty := by
      have := hr (Set.mem_univ x0)
      rw [Set.mem_iUnion₂] at this
      obtain ⟨g, hg, -⟩ := this
      exact ⟨g, hg⟩
    obtain ⟨G, hG⟩ := hrc.exists_eq_range hrne
    have hex : ∀ x, ∃ n, G n x ≠ φ (G n) := by
      intro x
      have := hr (Set.mem_univ x)
      rw [Set.mem_iUnion₂] at this
      obtain ⟨g, hg, hgx⟩ := this
      rw [hG] at hg
      obtain ⟨n, rfl⟩ := hg
      exact ⟨n, hgx⟩
    let h : X → ℕ := fun x => Nat.find (hex x)
    have hcont : Continuous h := by
      rw [continuous_discrete_rng]
      intro k
      have hpre : h ⁻¹' {k} =
          {x | G k x ≠ φ (G k)} ∩ ⋂ j ∈ Finset.range k, {x | G j x = φ (G j)} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range]
        show Nat.find (hex x) = k ↔ _
        rw [Nat.find_eq_iff]
        simp only [ne_eq, not_not]
      rw [hpre]
      apply IsOpen.inter
      · exact (G k).continuous.isOpen_preimage _ (isOpen_discrete ({φ (G k)}ᶜ))
      · apply isOpen_biInter_finset
        intro j _
        exact (G j).continuous.isOpen_preimage _ (isOpen_discrete {φ (G j)})
    let H : C(X, ℕ) := ⟨h, hcont⟩
    obtain ⟨x, hx⟩ := hfin (insert H ((Finset.range (φ H + 1)).image G))
    have hHx : Nat.find (hex x) = φ H := hx H (Finset.mem_insert_self _ _)
    apply Nat.find_spec (hex x)
    apply hx
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image_of_mem
    rw [Finset.mem_range]
    omega
  exact ⟨⟨hI, hI.injective⟩, hclosed⟩
