import OMAStatements.S_mo_289832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289832.main := by
  intro α _ X hne hher hsig hcompl
  classical
  have hempty : (∅ : Set α) ∈ X := by
    obtain ⟨A, hA⟩ := hne
    exact hher A hA ∅ (Set.empty_subset _)
  let m : ∀ s : Set α, MeasurableSet s → ENNReal := fun s _ => if s ∈ X then 0 else ⊤
  let μ : MeasureTheory.Measure α := MeasureTheory.Measure.ofMeasurable m
    (by simp [m, hempty]) (by
      intro f hf _
      by_cases hall : ∀ i, f i ∈ X
      · have hU := hsig f hall
        simp [m, hU, hall]
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have hU : (⋃ i, f i) ∉ X := fun h => hi (hher _ h _ (Set.subset_iUnion f i))
        simp only [m, if_neg hU]
        symm
        exact ENNReal.tsum_eq_top_of_eq_top ⟨i, by simp [hi]⟩)
  have hμ : ∀ s, MeasurableSet s → (μ s = 0 ↔ s ∈ X) := by
    intro s hs
    rw [MeasureTheory.Measure.ofMeasurable_apply s hs]
    simp only [m]
    split_ifs with h <;> simp [h]
  refine ⟨μ, ?_⟩
  ext N
  show N ∈ X ↔ ∃ N' : Set α, MeasurableSet N' ∧ N ⊆ N' ∧ μ N' = 0
  constructor
  · intro hN
    obtain ⟨A', hA', -, hmeas⟩ := hcompl N hN
    refine ⟨N ∪ A', hmeas, Set.subset_union_left, (hμ _ hmeas).2 ?_⟩
    have hU := hsig (fun n => if n = 0 then N else A')
      (fun n => by by_cases h : n = 0 <;> simp [h, hN, hA'])
    refine hher _ hU _ ?_
    intro x hx
    rcases hx with hx | hx
    · exact Set.mem_iUnion.2 ⟨0, by simpa using hx⟩
    · exact Set.mem_iUnion.2 ⟨1, by simpa using hx⟩
  · rintro ⟨N', hN', hsub, h0⟩
    exact hher N' ((hμ N' hN').1 h0) N hsub
