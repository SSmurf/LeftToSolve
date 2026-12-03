import OMAStatements.S_mo_285932
import Mathlib

open OMA.S_mo_285932 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_285932.main := by
  intro Ω _ P _ n k _ hk hkn X Y hX hY hX01 hY01 hPX hPY hind
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have key : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, Z ω = 0 ∨ Z ω = 1) →
      P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / k) → Integrable Z P ∧ ∫ ω, Z ω ∂P = 1 / k := by
    intro Z hZm hZ hP
    have hS : MeasurableSet (Z ⁻¹' {1}) := hZm (measurableSet_singleton 1)
    have e : Z = (Z ⁻¹' {1}).indicator 1 := by
      funext ω
      by_cases h : Z ω = 1
      · simp [Set.indicator, h]
      · have h0 := (hZ ω).resolve_right h
        simp [Set.indicator, h0]
    constructor
    · rw [e]
      exact (integrable_const (1 : ℝ)).indicator hS
    · have h1 : ∫ ω, Z ω ∂P = ∫ ω, (Z ⁻¹' {1}).indicator 1 ω ∂P := by
        conv_lhs => rw [e]
      rw [h1, integral_indicator_one hS, measureReal_def, hP,
        ENNReal.toReal_ofReal (by positivity)]
  have hXi := fun i => key (X i) (hX i) (hX01 i) (hPX i)
  have hYi := fun i => key (Y i) (hY i) (hY01 i) (hPY i)
  have hprod : ∀ a b, Integrable (fun ω => X a ω * Y b ω) P ∧
      ∫ ω, X a ω * Y b ω ∂P = 1 / k * (1 / k) := by
    intro a b
    have hi : IndepFun (X a) (Y b) P :=
      hind.indepFun (i := Sum.inl a) (j := Sum.inr b) (by simp)
    refine ⟨hi.integrable_mul (hXi a).1 (hYi b).1, ?_⟩
    rw [hi.integral_fun_mul_eq_mul_integral (hXi a).1.aestronglyMeasurable
      (hYi b).1.aestronglyMeasurable, (hXi a).2, (hYi b).2]
  have e1 : ∀ ω, ∑ i : ZMod n, X i ω * ∑ j ∈ Finset.range k, Y (i + (j : ZMod n)) ω =
      ∑ i : ZMod n, ∑ j ∈ Finset.range k, X i ω * Y (i + (j : ZMod n)) ω := fun ω =>
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp_rw [e1]
  rw [integral_finsetSum]
  · have e2 : ∀ i : ZMod n, ∫ ω, ∑ j ∈ Finset.range k, X i ω * Y (i + (j : ZMod n)) ω ∂P =
        ∑ _j ∈ Finset.range k, (1 / k * (1 / k) : ℝ) := by
      intro i
      rw [integral_finsetSum _ fun j _ => (hprod i _).1]
      exact Finset.sum_congr rfl fun j _ => (hprod i _).2
    simp_rw [e2]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Finset.card_range, nsmul_eq_mul]
    field_simp
  · intro i _
    exact integrable_finsetSum _ fun j _ => (hprod i _).1
