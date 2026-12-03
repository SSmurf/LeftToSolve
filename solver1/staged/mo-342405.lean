import OMAStatements.S_mo_342405

open OMA.S_mo_342405 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_342405.main := by
  intro C hconv hcomp hint
  obtain ⟨c0, hc0⟩ := hint
  have hbdd : Bornology.IsBounded C := hcomp.isBounded
  set μ : Measure Plane := Measure.hausdorffMeasure ((2 : ℕ) : ℝ) with hμ
  set D := Metric.diam C with hD
  set m := μ (interior C) with hm
  have hm_pos : 0 < m := isOpen_interior.measure_pos μ ⟨c0, hc0⟩
  set B := μ (Metric.closedBall c0 (2 * D)) with hB
  have hB_top : B ≠ ⊤ := ((isCompact_closedBall c0 (2 * D)).measure_lt_top).ne
  refine ⟨⌊(B / m).toReal⌋₊, ?_⟩
  intro ι φ hdisj i
  by_cases hfin : {j : ι | j ≠ i ∧ ((φ i '' C) ∩ (φ j '' C)).Nonempty}.Finite
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    set F := hfin.toFinset with hF
    have hmemF : ∀ j, j ∈ F ↔ j ≠ i ∧ ((φ i '' C) ∩ (φ j '' C)).Nonempty := by
      intro j
      rw [hF, Set.Finite.mem_toFinset]
      rfl
    -- each interior has measure m
    have hint_eq : ∀ j, μ (interior (φ j '' C)) = m := by
      intro j
      have h1 : (φ j) '' interior C = interior ((φ j) '' C) := (φ j).toHomeomorph.image_interior C
      rw [← h1, hμ, IsometryEquiv.hausdorffMeasure_image]
    -- the union of interiors lies in a ball around φ i c0
    have hsub : (⋃ j ∈ F, interior (φ j '' C)) ⊆ Metric.closedBall (φ i c0) (2 * D) := by
      intro x hx
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨j, hj, hxj⟩ := hx
      obtain ⟨_, ⟨q, hqi, hqj⟩⟩ := (hmemF j).1 hj
      have hxj' : x ∈ φ j '' C := interior_subset hxj
      have hbj : Bornology.IsBounded (φ j '' C) := (hcomp.image (φ j).continuous).isBounded
      have hbi : Bornology.IsBounded (φ i '' C) := (hcomp.image (φ i).continuous).isBounded
      have d1 : dist x q ≤ D := by
        have := Metric.dist_le_diam_of_mem hbj hxj' hqj
        rwa [(φ j).diam_image] at this
      have d2 : dist q (φ i c0) ≤ D := by
        have := Metric.dist_le_diam_of_mem hbi hqi (Set.mem_image_of_mem _ (interior_subset hc0))
        rwa [(φ i).diam_image] at this
      rw [Metric.mem_closedBall]
      linarith [dist_triangle x q (φ i c0)]
    have hball : μ (Metric.closedBall (φ i c0) (2 * D)) = B := by
      rw [← (φ i).image_closedBall, hμ, IsometryEquiv.hausdorffMeasure_image]
    have hunion : μ (⋃ j ∈ F, interior (φ j '' C)) = ∑ j ∈ F, μ (interior (φ j '' C)) := by
      apply measure_biUnion_finset
      · intro j _ j' _ hne
        exact hdisj j j' hne
      · intro j _
        exact isOpen_interior.measurableSet
    have hle : (F.card : ENNReal) * m ≤ B := by
      calc (F.card : ENNReal) * m = ∑ j ∈ F, μ (interior (φ j '' C)) := by
            rw [Finset.sum_congr rfl (fun j _ => hint_eq j), Finset.sum_const, nsmul_eq_mul]
        _ = μ (⋃ j ∈ F, interior (φ j '' C)) := hunion.symm
        _ ≤ μ (Metric.closedBall (φ i c0) (2 * D)) := measure_mono hsub
        _ = B := hball
    have hle2 : (F.card : ENNReal) ≤ B / m := (ENNReal.le_div_iff_mul_le (Or.inl hm_pos.ne')
      (Or.inr hB_top)).2 hle
    have hdiv_top : B / m ≠ ⊤ := ENNReal.div_ne_top hB_top hm_pos.ne'
    have hle3 : (F.card : ℝ) ≤ (B / m).toReal := by
      have := (ENNReal.toReal_le_toReal (by simp) hdiv_top).2 hle2
      simpa using this
    exact Nat.le_floor hle3
  · rw [Set.Infinite.ncard hfin]
    exact Nat.zero_le _
