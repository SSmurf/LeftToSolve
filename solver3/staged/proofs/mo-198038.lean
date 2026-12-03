import OMAStatements.S_mo_198038
import Mathlib

open MeasureTheory

open scoped Classical in
open OMA.S_mo_198038 in
theorem OMA.solution : type_of% @OMA.S_mo_198038.main := by
  intro Ω _ μ _ A hA c d U V hU hV hV0
  have hcU : Integrable (fun x => c * U x) μ := hU.const_mul c
  have hdV : Integrable (fun x => d * V x) μ := hV.const_mul d
  have hpay : payoff μ A c d U V = c * ∫ ω in A, U ω ∂μ - d * ∫ ω in A, V ω ∂μ := by
    unfold payoff
    rw [integral_piecewise hA hcU.integrableOn hdV.integrableOn, integral_const_mul,
      integral_const_mul]
    have h1 := integral_add_compl hA hV
    rw [hV0] at h1
    have h2 : ∫ ω in Aᶜ, V ω ∂μ = -∫ ω in A, V ω ∂μ := by linarith
    rw [h2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hpay, integral_sub hcU.integrableOn hdV.integrableOn, integral_const_mul,
      integral_const_mul]
  · intro h
    rw [hpay, h]
    ring
  · intro Z z hZm hZ hAB
    have hB : MeasurableSet {ω | z ≤ Z ω} := measurableSet_le measurable_const hZm
    set B := {ω | z ≤ Z ω} with hBdef
    have hh : Integrable (fun ω => Z ω - z) μ := hZ.sub (integrable_const z)
    have h1 : ∫ ω in A, (Z ω - z) ∂μ ≤ ∫ ω in A ∩ B, (Z ω - z) ∂μ := by
      rw [← integral_inter_add_sdiff hB hh.integrableOn]
      have h2 : ∫ ω in A \ B, (Z ω - z) ∂μ ≤ 0 := by
        apply setIntegral_nonpos (hA.diff hB)
        intro ω hω
        have : ¬ z ≤ Z ω := hω.2
        linarith
      linarith
    have h3 : ∫ ω in A ∩ B, (Z ω - z) ∂μ ≤ ∫ ω in B, (Z ω - z) ∂μ := by
      apply setIntegral_mono_set hh.integrableOn
      · filter_upwards [ae_restrict_mem hB] with ω hω
        have : z ≤ Z ω := hω
        simpa using this
      · exact Filter.Eventually.of_forall (fun ω hω => hω.2)
    have e1 : ∫ ω in A, (Z ω - z) ∂μ = ∫ ω in A, Z ω ∂μ - μ.real A * z := by
      rw [integral_sub hZ.integrableOn (integrable_const z).integrableOn, setIntegral_const,
        smul_eq_mul]
    have e2 : ∫ ω in B, (Z ω - z) ∂μ = ∫ ω in B, Z ω ∂μ - μ.real B * z := by
      rw [integral_sub hZ.integrableOn (integrable_const z).integrableOn, setIntegral_const,
        smul_eq_mul]
    rw [hAB] at e1
    linarith
