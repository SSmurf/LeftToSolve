import OMAStatements.S_mo_484099
import Mathlib

namespace OMA.Aux484099
open MeasureTheory ProbabilityTheory OMA.S_mo_484099

theorem prob (n : ℕ) : IsProbabilityMeasure (gauss n) := by
  unfold gauss; infer_instance

theorem int_norm (n : ℕ) : Integrable (fun z : Fin n → ℝ => ‖z‖) (gauss n) := by
  have h1 : Integrable (fun z : Fin n → ℝ => ∑ i, ‖z i‖) (gauss n) := by
    refine integrable_finset_sum _ fun i _ => ?_
    have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
    have := integrable_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i) hid
    exact this.norm
  refine Integrable.mono' h1 continuous_norm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_norm]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).2 fun i =>
    Finset.single_le_sum (f := fun i => ‖z i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem symm (n : ℕ) : MeasurePreserving (fun z : Fin n → ℝ => -z) (gauss n) (gauss n) := by
  have h := measurePreserving_pi (fun _ : Fin n => gaussianReal 0 1)
    (fun _ : Fin n => gaussianReal 0 1) (f := fun _ x => -x)
    (fun i => ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩)
  exact h

end OMA.Aux484099

open OMA.Aux484099 MeasureTheory OMA.S_mo_484099 in
theorem OMA.solution : type_of% @OMA.S_mo_484099.main := by
  intro n x hx
  haveI := prob n
  have hz := int_norm n
  have hxz : Integrable (fun z : Fin n → ℝ => ‖x + z‖) (gauss n) := by
    refine Integrable.mono' ((integrable_const ‖x‖).add hz)
      (continuous_const.add continuous_id).norm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_norm]
    exact norm_add_le x z
  have hF : F n x = (∫ z, ‖x + z‖ ∂(gauss n)) - ∫ z, ‖z‖ ∂(gauss n) := integral_sub hxz hz
  have hup : (∫ z, ‖x + z‖ ∂(gauss n)) ≤ ‖x‖ + ∫ z, ‖z‖ ∂(gauss n) := by
    have h1 : (∫ z, ‖x + z‖ ∂(gauss n)) ≤ ∫ z, (‖x‖ + ‖z‖) ∂(gauss n) :=
      integral_mono hxz ((integrable_const ‖x‖).add hz) (fun z => norm_add_le x z)
    rw [integral_add (integrable_const ‖x‖) hz] at h1
    simpa using h1
  have he : MeasurableEmbedding (fun z : Fin n → ℝ => -z) :=
    (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding
  have hsym : (∫ z, ‖x + -z‖ ∂(gauss n)) = ∫ z, ‖x + z‖ ∂(gauss n) :=
    (symm n).integral_comp he (fun z => ‖x + z‖)
  have hxz' : Integrable (fun z : Fin n → ℝ => ‖x + -z‖) (gauss n) := by
    refine Integrable.mono' ((integrable_const ‖x‖).add hz)
      (continuous_const.add continuous_neg).norm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_norm]
    calc ‖x + -z‖ ≤ ‖x‖ + ‖-z‖ := norm_add_le _ _
      _ = ‖x‖ + ‖z‖ := by rw [norm_neg]
  have hlow : 2 * ‖x‖ ≤ (∫ z, ‖x + z‖ ∂(gauss n)) + ∫ z, ‖x + -z‖ ∂(gauss n) := by
    rw [← integral_add hxz hxz']
    have h1 : (∫ z : Fin n → ℝ, 2 * ‖x‖ ∂(gauss n)) ≤ ∫ z, (‖x + z‖ + ‖x + -z‖) ∂(gauss n) := by
      refine integral_mono (integrable_const _) (hxz.add hxz') (fun z => ?_)
      have h2 : ‖(x + z) + (x + -z)‖ ≤ ‖x + z‖ + ‖x + -z‖ := norm_add_le _ _
      have h3 : (x + z) + (x + -z) = (2 : ℝ) • x := by rw [two_smul]; abel
      rw [h3, norm_smul] at h2
      simpa using h2
    simpa using h1
  rw [hsym] at hlow
  rw [hF]
  constructor <;> linarith
