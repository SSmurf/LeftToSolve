import OMAStatements.S_mo_92517

theorem OMA.solution : type_of% @OMA.S_mo_92517.main := by
  intro V H
  classical
  obtain ⟨B, hB⟩ : ∃ B : V → ℕ → Set (V ⊕ (V × V × ℕ)), ∀ u N z, z ∈ B u N ↔
      (z = Sum.inl u ∨ ∃ a b n, z = Sum.inr (a, b, n) ∧ H.Adj a b ∧ (a = u ∨ b = u) ∧ N ≤ n) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Set (Set (V ⊕ (V × V × ℕ))), ∀ s, s ∈ G ↔
      ((∃ p, s = {Sum.inr p}) ∨ (∃ u N, s = B u N)) := ⟨_, fun _ => Iff.rfl⟩
  letI T : TopologicalSpace (V ⊕ (V × V × ℕ)) := TopologicalSpace.generateFrom G
  have hopenB : ∀ u N, IsOpen (B u N) := fun u N =>
    TopologicalSpace.isOpen_generateFrom_of_mem ((hG _).mpr (Or.inr ⟨u, N, rfl⟩))
  have hopenP : ∀ p, IsOpen ({Sum.inr p} : Set (V ⊕ (V × V × ℕ))) := fun p =>
    TopologicalSpace.isOpen_generateFrom_of_mem ((hG _).mpr (Or.inl ⟨p, rfl⟩))
  have hnhd : ∀ U : Set (V ⊕ (V × V × ℕ)), TopologicalSpace.GenerateOpen G U →
      ∀ u, Sum.inl u ∈ U → ∃ N, B u N ⊆ U := by
    intro U hU
    induction hU with
    | basic s hs =>
      intro u hu
      rcases (hG s).mp hs with ⟨p, rfl⟩ | ⟨w, N, rfl⟩
      · simp at hu
      · rcases (hB w N _).mp hu with h | ⟨a, b, n, h, -⟩
        · obtain rfl : u = w := Sum.inl_injective h
          exact ⟨N, subset_rfl⟩
        · exact absurd h Sum.inl_ne_inr
    | univ =>
      intro u _
      exact ⟨0, Set.subset_univ _⟩
    | inter s t _ _ ihs iht =>
      intro u hu
      obtain ⟨N₁, h₁⟩ := ihs u hu.1
      obtain ⟨N₂, h₂⟩ := iht u hu.2
      refine ⟨max N₁ N₂, fun z hz => ⟨h₁ ?_, h₂ ?_⟩⟩
      · rcases (hB u _ z).mp hz with h | ⟨a, b, n, h, hab, hu', hn⟩
        · exact (hB u N₁ z).mpr (Or.inl h)
        · exact (hB u N₁ z).mpr (Or.inr ⟨a, b, n, h, hab, hu', le_trans (le_max_left _ _) hn⟩)
      · rcases (hB u _ z).mp hz with h | ⟨a, b, n, h, hab, hu', hn⟩
        · exact (hB u N₂ z).mpr (Or.inl h)
        · exact (hB u N₂ z).mpr (Or.inr ⟨a, b, n, h, hab, hu', le_trans (le_max_right _ _) hn⟩)
    | sUnion S _ ih =>
      intro u hu
      obtain ⟨s, hsS, hus⟩ := hu
      obtain ⟨N, hN⟩ := ih s hsS u hus
      exact ⟨N, hN.trans (Set.subset_sUnion_of_mem hsS)⟩
  refine ⟨V ⊕ (V × V × ℕ), T, Sum.inl, Sum.inl_injective, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨hne, hns⟩
      by_contra hadj
      apply hns
      refine ⟨B u 0, B v 0, hopenB u 0, hopenB v 0, ?_, ?_, ?_⟩
      · rw [Set.singleton_subset_iff, hB]
        exact Or.inl rfl
      · rw [Set.singleton_subset_iff, hB]
        exact Or.inl rfl
      · rw [Set.disjoint_left]
        intro z hz1 hz2
        have huv : u ≠ v := fun h => hne (h ▸ rfl)
        rcases (hB u 0 z).mp hz1 with h1 | ⟨a, b, n, h1, hab, hau, -⟩ <;>
          rcases (hB v 0 z).mp hz2 with h2 | ⟨a', b', n', h2, -, hav, -⟩
        · exact hne (h1.symm.trans h2)
        · rw [h1] at h2
          exact Sum.inl_ne_inr h2
        · rw [h1] at h2
          exact Sum.inr_ne_inl h2
        · rw [h1] at h2
          simp only [Sum.inr.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          rcases hau with rfl | rfl <;> rcases hav with h3 | h3
          · exact huv h3
          · rw [← h3] at hadj
            exact hadj hab
          · rw [← h3] at hadj
            exact hadj hab.symm
          · exact huv h3
    · intro hadj
      refine ⟨fun h => H.ne_of_adj hadj (Sum.inl_injective h), ?_⟩
      rintro ⟨U, W, hU, hW, hsU, hsW, hUW⟩
      obtain ⟨N, hN⟩ := hnhd U hU u (hsU (Set.mem_singleton _))
      obtain ⟨M, hM⟩ := hnhd W hW v (hsW (Set.mem_singleton _))
      have h1 : (Sum.inr (u, v, max N M) : V ⊕ (V × V × ℕ)) ∈ U :=
        hN ((hB u N _).mpr (Or.inr ⟨u, v, max N M, rfl, hadj, Or.inl rfl, le_max_left _ _⟩))
      have h2 : (Sum.inr (u, v, max N M) : V ⊕ (V × V × ℕ)) ∈ W :=
        hM ((hB v M _).mpr (Or.inr ⟨u, v, max N M, rfl, hadj, Or.inr rfl, le_max_right _ _⟩))
      exact Set.disjoint_left.mp hUW h1 h2
  · intro x hx y hxy
    obtain ⟨hne, hns⟩ := hxy
    rcases x with u | p
    · exact hx ⟨u, rfl⟩
    · apply hns
      rcases y with w | q
      · obtain ⟨a, b, n⟩ := p
        refine ⟨{Sum.inr (a, b, n)}, B w (n + 1), hopenP _, hopenB w (n + 1), subset_rfl, ?_, ?_⟩
        · rw [Set.singleton_subset_iff, hB]
          exact Or.inl rfl
        · rw [Set.disjoint_singleton_left, hB]
          rintro (h | ⟨a', b', n', h, -, -, hn⟩)
          · exact Sum.inr_ne_inl h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
            obtain ⟨-, -, hnn⟩ := h
            omega
      · refine ⟨{Sum.inr p}, {Sum.inr q}, hopenP p, hopenP q, subset_rfl, subset_rfl, ?_⟩
        rw [Set.disjoint_singleton]
        exact hne
