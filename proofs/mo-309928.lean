import OMAStatements.S_mo_309928
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309928.main := by
  intro X _ _ T hT p ε hε
  obtain ⟨t, -, htfin, ht⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (Set.univ : Set X)) (half_pos hε)
  have hc : ∀ y : X, ∃ c ∈ htfin.toFinset, dist y c < ε / 2 := by
    intro y
    have := ht (Set.mem_univ y)
    simp only [Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨c, hct, hd⟩ := this
    exact ⟨c, htfin.mem_toFinset.mpr hct, hd⟩
  choose g hg hgd using hc
  refine ⟨htfin.toFinset.card, fun x => ?_⟩
  have key : ∀ k1 k2 : ℕ, k1 < k2 → k2 < htfin.toFinset.card + 1 →
      g (T^[p * k1] x) = g (T^[p * k2] x) →
      ∃ n a : ℕ, n ≤ htfin.toFinset.card ∧ n ≠ 0 ∧ a ≤ p * (htfin.toFinset.card - n) ∧
        dist (T^[a + p * n] x) (T^[a] x) < ε := by
    intro k1 k2 hlt hk2 heq
    refine ⟨k2 - k1, p * k1, by omega, by omega, ?_, ?_⟩
    · apply Nat.mul_le_mul_left; omega
    · have e : p * k1 + p * (k2 - k1) = p * k2 := by rw [← Nat.mul_add]; congr 1; omega
      rw [e]
      calc dist (T^[p * k2] x) (T^[p * k1] x)
          ≤ dist (T^[p * k2] x) (g (T^[p * k2] x)) + dist (g (T^[p * k2] x)) (T^[p * k1] x) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            apply add_lt_add (hgd _)
            rw [← heq, dist_comm]; exact hgd _
        _ = ε := by ring
  obtain ⟨k1, hk1, k2, hk2, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (htfin.toFinset.card + 1)) (t := htfin.toFinset) (by simp)
    (f := fun k => g (T^[p * k] x)) (fun k _ => hg _)
  rw [Finset.mem_range] at hk1 hk2
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k1 k2 h hk2 heq
  · exact key k2 k1 h hk1 heq.symm
