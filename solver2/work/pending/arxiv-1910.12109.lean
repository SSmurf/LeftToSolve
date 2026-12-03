import OMAStatements.S_arxiv_1910_12109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12109.main := by
  intro V G hD hC f hf
  classical
  have hL : ∀ u, (∃ i, G.Adj u (f i)) → ∀ j l, j ≠ l → G.Adj u (f j) ∨ G.Adj u (f l) := by
    rintro u ⟨i0, hi0⟩ j l hjl
    by_contra hcon
    rw [not_or] at hcon
    exact hC u (f i0) (f j) (f l) (fun h => hjl (f.injective h)) hi0 hcon.1 hcon.2 (hf i0 j)
      (hf i0 l) (hf j l)
  have hcard : ∀ u, (∃ i, G.Adj u (f i)) →
      (Finset.univ.filter fun i => ¬ G.Adj u (f i)).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    rcases hL u hu a b hab with h | h
    · exact (Finset.mem_filter.mp ha).2 h
    · exact (Finset.mem_filter.mp hb).2 h
  have hN : ∀ u v, G.Adj u v → (∃ i, G.Adj u (f i)) → (∃ i, G.Adj v (f i)) → False := by
    intro u v huv hu hv
    have h1 := hcard u hu
    have h2 := hcard v hv
    have h3 : 1 < ((Finset.univ.filter fun i => ¬ G.Adj u (f i)) ∪
        (Finset.univ.filter fun i => ¬ G.Adj v (f i)))ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_union_le (Finset.univ.filter fun i => ¬ G.Adj u (f i))
        (Finset.univ.filter fun i => ¬ G.Adj v (f i))
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h3
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_not] at hi hj
    exact hD u v (f i) (f j) (fun h => hij (f.injective h)) huv hi.1 hj.1 hi.2 hj.2 (hf i j)
  have hI : ∀ u v, G.Adj u v → ¬ (∃ i, G.Adj u (f i)) → ¬ (∃ i, G.Adj v (f i)) → False := by
    intro u v huv hu hv
    rw [not_exists] at hu hv
    exact hC u v (f 0) (f 1) (fun h => by have := f.injective h; simp at this) huv (hu 0) (hu 1)
      (hv 0) (hv 1) (hf 0 1)
  show G.Colorable 2
  refine ⟨SimpleGraph.Coloring.mk (fun v => if (∃ i, G.Adj v (f i)) then (1 : Fin 2) else 0) ?_⟩
  intro u v huv heq
  by_cases hu : ∃ i, G.Adj u (f i) <;> by_cases hv : ∃ i, G.Adj v (f i)
  · exact hN u v huv hu hv
  · simp [hu, hv] at heq
  · simp [hu, hv] at heq
  · exact hI u v huv hu hv
