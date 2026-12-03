import OMAStatements.S_mo_184818
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open OMA.S_mo_184818 in
theorem OMA.solution : type_of% @OMA.S_mo_184818.main := by
  intro μ σ a b ha hb B hB
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero _ ha.ne'
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero _ hb.ne'
  have hsq : Measurable sqVar := by
    have hc : Continuous sqVar := Continuous.subtype_mk (continuous_pow 2) sq_nonneg
    exact hc.measurable
  have hsv : ∀ s : ℝ, s ≠ 0 → sqVar s ≠ 0 := by
    intro s hs h
    apply hs
    have h2 : s ^ 2 = 0 := congrArg NNReal.toReal h
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by
    rw [ae_iff]
    simp
  have h1 : ∀ m, ∫⁻ s, gaussianReal m (sqVar s) B ∂gaussianReal σ (b ^ 2) =
      ∫⁻ s, gaussianPDF σ (b ^ 2) s * ∫⁻ x in B, gaussianPDF m (sqVar s) x := by
    intro m
    rw [gaussianReal_of_var_ne_zero σ hb2, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    refine lintegral_congr_ae ?_
    filter_upwards [hne] with s hs
    rw [Pi.mul_apply, gaussianReal_apply _ (hsv s hs)]
  calc (∫⁻ m, ∫⁻ s, (gaussianReal m (sqVar s)) B ∂gaussianReal σ (b ^ 2) ∂gaussianReal μ (a ^ 2))
      = ∫⁻ m, (∫⁻ s, gaussianPDF σ (b ^ 2) s * ∫⁻ x in B, gaussianPDF m (sqVar s) x)
          ∂gaussianReal μ (a ^ 2) := lintegral_congr h1
    _ = ∫⁻ m, gaussianPDF μ (a ^ 2) m *
          ∫⁻ s, gaussianPDF σ (b ^ 2) s * ∫⁻ x in B, gaussianPDF m (sqVar s) x := by
        rw [gaussianReal_of_var_ne_zero μ ha2, lintegral_withDensity_eq_lintegral_mul_non_measurable _
          (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
        rfl
    _ = ∫⁻ m, ∫⁻ s, ∫⁻ x in B,
          gaussianPDF m (sqVar s) x * gaussianPDF μ (a ^ 2) m * gaussianPDF σ (b ^ 2) s := by
        refine lintegral_congr fun m => ?_
        rw [← lintegral_const_mul' _ _ gaussianPDF_ne_top]
        refine lintegral_congr fun s => ?_
        rw [← lintegral_const_mul' _ _ gaussianPDF_ne_top, ← lintegral_const_mul' _ _ gaussianPDF_ne_top]
        refine lintegral_congr fun x => ?_
        ring
    _ = ∫⁻ m, ∫⁻ x in B, ∫⁻ s,
          gaussianPDF m (sqVar s) x * gaussianPDF μ (a ^ 2) m * gaussianPDF σ (b ^ 2) s := by
        refine lintegral_congr fun m => ?_
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact ((measurable_uncurry_gaussianPDF.comp (measurable_const.prodMk
          ((hsq.comp measurable_fst).prodMk measurable_snd))).mul measurable_const).mul
          ((measurable_gaussianPDF _ _).comp measurable_fst)
    _ = _ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        show Measurable fun q : ℝ × ℝ => ∫⁻ s,
          gaussianPDF q.1 (sqVar s) q.2 * gaussianPDF μ (a ^ 2) q.1 * gaussianPDF σ (b ^ 2) s
        refine Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × ℝ =>
          gaussianPDF p.1.1 (sqVar p.2) p.1.2 * gaussianPDF μ (a ^ 2) p.1.1 * gaussianPDF σ (b ^ 2) p.2) ?_
        exact ((measurable_uncurry_gaussianPDF.comp (measurable_fst.fst.prodMk
          ((hsq.comp measurable_snd).prodMk measurable_fst.snd))).mul
          ((measurable_gaussianPDF _ _).comp measurable_fst.fst)).mul
          ((measurable_gaussianPDF _ _).comp measurable_snd)
