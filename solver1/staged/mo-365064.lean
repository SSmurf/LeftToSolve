import OMAStatements.S_mo_365064

/-- Hall's condition: for a set `s` of rows, `|s|` is the total weight on `s`, all of it on
neighbours of `s`, which is at most `|N(s)| * wY ≤ |N(s)|`. -/
theorem OMA.solution : type_of% @OMA.S_mo_365064.main := by
  intro X Y _ _ adj w wY _ hw0 hadj hrow hcol hwY
  classical
  let t : X → Finset Y := fun x => Finset.univ.filter (adj x)
  suffices hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
    exact ⟨f, hf, fun x => (Finset.mem_filter.1 (hft x)).2⟩
  intro s
  have h1 : (s.card : ℝ) = ∑ x ∈ s, ∑ y ∈ s.biUnion t, w x y := by
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← hrow x]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    apply hadj
    intro ha
    exact hy (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩)
  have h2 : ∑ x ∈ s, ∑ y ∈ s.biUnion t, w x y ≤ ∑ y ∈ s.biUnion t, ∑ x, w x y := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro y _
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hw0 x y)
  have h3 : ∑ y ∈ s.biUnion t, ∑ x, w x y = (s.biUnion t).card * wY := by
    rw [Finset.sum_congr rfl (fun y _ => hcol y), Finset.sum_const, nsmul_eq_mul]
  have h4 : ((s.biUnion t).card : ℝ) * wY ≤ (s.biUnion t).card :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hwY
  have h5 : (s.card : ℝ) ≤ (s.biUnion t).card := by linarith
  exact_mod_cast h5
