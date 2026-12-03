import OMAStatements.S_mo_257494
import Mathlib

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  have hF : ∀ x : ℝ, OMA.S_mo_257494.F x =
      ∫ v in (0:ℝ)..1, if 0 ≤ x then max (v - 1/4 - x) 0 else 0 := by
    intro x; unfold OMA.S_mo_257494.F
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp
  have h1 : ∀ x : ℝ, x < 0 → OMA.S_mo_257494.F x = 0 := by
    intro x hx
    rw [hF x]; simp [not_le.mpr hx]
  have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ 3/4 → OMA.S_mo_257494.F x = (3/4-x)^2/2 := by
    intro x hx0 hx1
    rw [hF x]; simp only [if_pos hx0]
    have hcont : Continuous fun v : ℝ => max (v - 1/4 - x) 0 := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1/4 + x)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have e1 : ∫ v in (0:ℝ)..(1/4 + x), max (v - 1/4 - x) 0 = ∫ v in (0:ℝ)..(1/4 + x), (0:ℝ) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (by linarith)] at hv
      exact max_eq_right (by linarith [hv.2])
    have e2 : ∫ v in (1/4 + x)..(1:ℝ), max (v - 1/4 - x) 0 = ∫ v in (1/4 + x)..(1:ℝ), (v - (1/4 + x)) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (by linarith)] at hv
      rw [max_eq_left (by linarith [hv.1])]; ring
    rw [e1, e2]
    simp
    ring
  refine ⟨h1, h2, fun hc => ?_⟩
  have t1 : Tendsto OMA.S_mo_257494.F (𝓝[<] 0) (𝓝 (OMA.S_mo_257494.F 0)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto OMA.S_mo_257494.F (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (h1 x hx).symm)
  have := tendsto_nhds_unique t1 t2
  rw [h2 0 le_rfl (by norm_num)] at this
  norm_num at this
