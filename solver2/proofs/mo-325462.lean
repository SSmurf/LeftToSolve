import OMAStatements.S_mo_325462
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_325462.main := by
  intro f hf ⟨C, hC⟩ n μ hμ ε hε
  have := hμ
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (Set.Icc (0 : ℝ) 1), ν = ∑ i, μ i := ⟨_, rfl⟩
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hle : ∀ i, μ i ≤ ν := by
    intro i
    refine Measure.le_iff.mpr fun s _ => ?_
    rw [hν, Measure.coe_finsetSum, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun j => μ j s) (fun _ _ => zero_le) (Finset.mem_univ i)
  have hfi : Integrable f ν := by
    refine Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => ?_)
    simpa using hC x
  obtain ⟨g, hg, hgi⟩ := hfi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  refine ⟨g.toContinuousMap, fun i => ?_⟩
  have hfi' : Integrable f (μ i) := hfi.mono_measure (hle i)
  have hgi' : Integrable g (μ i) := hgi.mono_measure (hle i)
  have hsub : Integrable (fun x => ‖f x - g x‖) ν := (hfi.sub hgi).norm
  calc |∫ x, g.toContinuousMap x ∂(μ i) - ∫ x, f x ∂(μ i)|
      = |∫ x, (g x - f x) ∂(μ i)| := by
        show |∫ x, g x ∂(μ i) - ∫ x, f x ∂(μ i)| = _
        rw [← integral_sub hgi' hfi']
    _ ≤ ∫ x, |g x - f x| ∂(μ i) := abs_integral_le_integral_abs
    _ ≤ ∫ x, ‖f x - g x‖ ∂ν := by
        have : (fun x => |g x - f x|) = fun x => ‖f x - g x‖ := by
          funext x
          rw [Real.norm_eq_abs, abs_sub_comm]
        rw [this]
        exact integral_mono_measure (hle i) (Filter.Eventually.of_forall fun x => norm_nonneg _) hsub
    _ ≤ ε / 2 := hg
    _ < ε := half_lt_self hε
