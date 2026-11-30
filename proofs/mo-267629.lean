import OMAStatements.S_mo_267629
import Mathlib

open OMA.S_mo_267629 TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_267629.main := by
  intro E _ _ _ _
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    intro U hU
    have hU' : IsOpen U := hU
    have key : U = ⋃ n : ℕ, ⋃ q : ℚ,
        ⋃ (_ : Metric.closedBall (denseSeq E n) (q : ℝ) ⊆ U),
          Metric.closedBall (denseSeq E n) (q : ℝ) := by
      ext y
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hy
        obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU' y hy
        obtain ⟨n, hn⟩ := (denseRange_denseSeq E).exists_dist_lt y (show 0 < ε / 3 by positivity)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε / 3 < ε / 2 by linarith)
        refine ⟨n, q, ?_, ?_⟩
        · intro z hz
          apply hεU
          rw [Metric.mem_closedBall] at hz
          rw [Metric.mem_ball]
          calc dist z y ≤ dist z (denseSeq E n) + dist (denseSeq E n) y := dist_triangle _ _ _
            _ < ε := by rw [dist_comm (denseSeq E n) y]; linarith
        · rw [Metric.mem_closedBall]; linarith
      · rintro ⟨n, q, hsub, hy⟩
        exact hsub hy
    rw [key]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun q =>
      MeasurableSet.iUnion fun _ => ?_
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨Metric.isClosed_closedBall, convex_closedBall _ _⟩
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    exact hs.1.measurableSet
