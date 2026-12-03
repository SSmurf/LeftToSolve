import OMAStatements.S_mo_51281
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_51281.main := by
  intro Ω mΩ μ _ R hR hint s hs ν
  have hm : MeasurableSpace.comap R inferInstance ≤ mΩ := hR.comap_le
  set Z : ℝ := ∫ x, Real.exp (-R x) ∂μ with hZ
  set h : Ω → ℝ := fun x => Real.exp (-R x) / Z with hh
  have hhm : StronglyMeasurable[MeasurableSpace.comap R inferInstance] h := by
    have h1 : Measurable (fun r : ℝ => Real.exp (-r) / Z) := by fun_prop
    have h2 : Measurable[MeasurableSpace.comap R inferInstance] R := comap_measurable R
    exact (h1.comp h2).stronglyMeasurable
  have hhint : Integrable h μ := hint.div_const Z
  have hg : Integrable (s.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hfg : Integrable (h * s.indicator (fun _ : Ω => (1 : ℝ))) μ := by
    have : h * s.indicator (fun _ : Ω => (1 : ℝ)) = s.indicator h := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [this]
    exact hhint.indicator hs
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ) hhm hfg hg
  have hrhs : ∫ x, (condExp (MeasurableSpace.comap R inferInstance) μ
      (s.indicator (fun _ ↦ (1 : ℝ)))) x ∂ν = ∫ x in s, h x ∂μ := by
    show ∫ x, _ ∂(μ.tilted fun x => -R x) = _
    rw [integral_tilted]
    have e1 : ∫ x, (Real.exp (-R x) / ∫ x, Real.exp (-R x) ∂μ) •
        (condExp (MeasurableSpace.comap R inferInstance) μ (s.indicator (fun _ ↦ (1 : ℝ)))) x ∂μ
        = ∫ x, (condExp (MeasurableSpace.comap R inferInstance) μ
          (h * s.indicator (fun _ ↦ (1 : ℝ)))) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hpull] with x hx
      rw [hx]
      rfl
    rw [e1, integral_condExp hm, ← integral_indicator hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hrhs]
  show ((μ.tilted fun x => -R x) s).toReal = _
  rw [tilted_apply_eq_ofReal_integral _ s, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg hs fun x _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun x => (Real.exp_pos _).le)
