import OMAStatements.S_arxiv_2511_14304

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14304.main := by
  intro V _ _ G _ r hr hreg hcut
  classical
  rw [SimpleGraph.tutte]
  intro u hu
  unfold SimpleGraph.IsTutteViolator at hu
  set H : G.Subgraph := (⊤ : G.Subgraph).deleteVerts u with hH
  set K := H.coe with hK
  let X : K.ConnectedComponent → Finset V := fun c => c.supp.toFinset.image Subtype.val
  have hXcard : ∀ c : K.ConnectedComponent, (X c).card = c.supp.ncard := by
    intro c
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  let E : K.ConnectedComponent → Finset (V × V) := fun c =>
    (X c ×ˢ (X c)ᶜ).filter (fun p => G.Adj p.1 p.2)
  have hA : ∀ c, ∀ p ∈ E c, p.2 ∈ u.toFinset := by
    intro c p hp
    simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    obtain ⟨⟨h1, h2⟩, hadj⟩ := hp
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h1
    rw [Set.mem_toFinset] at hw
    by_contra hp2
    rw [Set.mem_toFinset] at hp2
    have hp2v : p.2 ∈ H.verts := by
      simp [hH, hp2]
    have hHadj : H.Adj p.1 p.2 := by
      have hw2 := w.2
      rw [← hwv] at hadj ⊢
      simp only [hH, Subgraph.deleteVerts_adj, Subgraph.top_adj] at hw2 ⊢
      simp only [hH, Subgraph.deleteVerts_verts, Set.mem_sdiff] at hw2 hp2v
      exact ⟨hw2.1, hw2.2, hp2v.1, hp2v.2, hadj⟩
    have hv : p.1 ∈ ((↑) : H.verts → V) '' (c : Set H.verts) := ⟨w, hw, hwv⟩
    obtain ⟨w', hw', hw'v⟩ := ConnectedComponent.mem_coe_supp_of_adj hv hp2v hHadj
    exact h2 (Finset.mem_image.2 ⟨w', Set.mem_toFinset.2 hw', hw'v⟩)
  have hB : ∀ c c' : K.ConnectedComponent, c ≠ c' → Disjoint (X c) (X c') := by
    intro c c' hne
    refine Finset.disjoint_left.2 fun v hv hv' => hne ?_
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hv
    obtain ⟨w', hw', hw'v⟩ := Finset.mem_image.1 hv'
    rw [Set.mem_toFinset] at hw hw'
    have hww : w = w' := Subtype.ext (hwv.trans hw'v.symm)
    subst hww
    rw [ConnectedComponent.mem_supp_iff] at hw hw'
    exact hw.symm.trans hw'
  have hdisj : ((K.oddComponents.toFinset : Finset K.ConnectedComponent) :
      Set K.ConnectedComponent).PairwiseDisjoint E := by
    intro c _ c' _ hne
    refine Finset.disjoint_left.2 fun p hp hp' => ?_
    simp only [E, Finset.mem_filter, Finset.mem_product] at hp hp'
    exact Finset.disjoint_left.1 (hB c c' hne) hp.1.1 hp'.1.1
  let S : Finset (V × V) := (Finset.univ ×ˢ u.toFinset).filter (fun p => G.Adj p.1 p.2)
  have hsub : K.oddComponents.toFinset.biUnion E ⊆ S := by
    intro p hp
    obtain ⟨c, _, hpc⟩ := Finset.mem_biUnion.1 hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hA c p hpc, (Finset.mem_filter.1 hpc).2⟩
  have hS : S.card = r * u.toFinset.card := by
    simp only [S, Finset.card_filter, Finset.sum_product_right]
    rw [Finset.sum_congr rfl (g := fun _ => r), Finset.sum_const, smul_eq_mul, mul_comm]
    intro y _
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun x => G.Adj x y) = G.neighborFinset y := by
      ext x
      simp [G.adj_comm]
    rw [this, G.card_neighborFinset_eq_degree, hreg y]
  have hmain : r * K.oddComponents.ncard ≤ r * u.ncard := by
    calc r * K.oddComponents.ncard = ∑ c ∈ K.oddComponents.toFinset, r := by
          rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card', mul_comm]
      _ ≤ ∑ c ∈ K.oddComponents.toFinset, (E c).card := by
          refine Finset.sum_le_sum fun c hc => hcut (X c) ?_
          rw [hXcard]
          exact (Set.mem_toFinset (s := K.oddComponents)).1 hc
      _ = (K.oddComponents.toFinset.biUnion E).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ = r * u.ncard := by rw [hS, Set.ncard_eq_toFinset_card']
  have := Nat.le_of_mul_le_mul_left hmain hr
  omega
