import OMAStatements.S_mo_304470

open OMA.S_mo_304470 in
/-- On an antichain every generating set is the complement of a point, so every open set is
empty or cofinite; two disjoint nonempty cofinite sets cannot exist in an infinite type. -/
theorem OMA.solution : type_of% @OMA.S_mo_304470.main := by
  intro X _ hinf hanti hT2
  let _ : TopologicalSpace X := orderTop X
  have key : ∀ U : Set X, TopologicalSpace.GenerateOpen
      ({S | ∃ x : X, S = {y | ¬ x ≤ y}} ∪ {S | ∃ x : X, S = {y | ¬ y ≤ x}}) U →
      U = ∅ ∨ Uᶜ.Finite := by
    intro U hU
    induction hU with
    | basic s hs =>
      right
      rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · apply (Set.finite_singleton x).subset
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hy
        by_contra hne
        exact hanti x y (fun h => hne (h ▸ rfl)) hy
      · apply (Set.finite_singleton x).subset
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hy
        by_contra hne
        exact hanti y x hne hy
    | univ => right; simp
    | inter s t _ _ ihs iht =>
      rcases ihs with h | h
      · left; simp [h]
      rcases iht with h' | h'
      · left; simp [h']
      right
      rw [Set.compl_inter]
      exact h.union h'
    | sUnion S _ ih =>
      by_cases hS : ∀ s ∈ S, s = ∅
      · left
        exact Set.sUnion_eq_empty.2 hS
      · push Not at hS
        obtain ⟨s, hs, hne⟩ := hS
        right
        rcases ih s hs with h | h
        · exact absurd h hne.ne_empty
        · exact h.subset (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hs))
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hxy
  rcases key u hu with h | h
  · rw [h] at hxu; exact hxu
  rcases key v hv with h' | h'
  · rw [h'] at hyv; exact hyv
  have hfin : (Set.univ : Set X).Finite := by
    have : (u ∩ v)ᶜ = Set.univ := by
      rw [Set.disjoint_iff_inter_eq_empty.1 huv, Set.compl_empty]
    rw [← this, Set.compl_inter]
    exact h.union h'
  exact Set.infinite_univ hfin
