import OMAStatements.S_mo_398305
import Mathlib

namespace OMA.Aux398305

open MeasureTheory

lemma part1 (p q : ℕ) (t : ℝ) (hq : 0 < q) (ht : 0 < t) (ht1 : t ≤ 1) :
    volume {x : ℝ | x ∈ Set.Icc 0 1 ∧ 0 ≤ t ^ p - x ^ q} =
      ENNReal.ofReal (t ^ ((p : ℝ) / q)) := by
  set s : ℝ := t ^ ((p : ℝ) / q) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg ht.le _
  have hs1 : s ≤ 1 := Real.rpow_le_one ht.le ht1 (by positivity)
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsq : s ^ q = t ^ p := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, div_mul_cancel₀ _ hq', Real.rpow_natCast]
  have hset : {x : ℝ | x ∈ Set.Icc 0 1 ∧ 0 ≤ t ^ p - x ^ q} = Set.Icc 0 s := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, h⟩
      refine ⟨hx0, ?_⟩
      have h' : x ^ q ≤ s ^ q := by rw [hsq]; linarith
      exact (pow_le_pow_iff_left₀ hx0 hs0 hq.ne').mp h'
    · rintro ⟨hx0, hxs⟩
      refine ⟨⟨hx0, hxs.trans hs1⟩, ?_⟩
      have h' : x ^ q ≤ s ^ q := pow_le_pow_left₀ hx0 hxs q
      rw [hsq] at h'
      linarith
  rw [hset, Real.volume_Icc, sub_zero]

lemma part2 (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    volume {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧ z.1 * z.2 ≤ t} =
      ENNReal.ofReal (t + t * Real.log (1 / t)) := by
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧ z.1 * z.2 ≤ t} :=
    (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
      (measurableSet_le (measurable_fst.mul measurable_snd) measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hsl : ∀ x : ℝ, volume (Prod.mk x ⁻¹'
      {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧ z.1 * z.2 ≤ t}) =
      (Set.Icc (0 : ℝ) t).indicator (fun _ => (1 : ENNReal)) x +
        (Set.Ioc t 1).indicator (fun x => ENNReal.ofReal (t / x)) x := by
    intro x
    by_cases h1 : x ∈ Set.Icc 0 t
    · have h2 : x ∉ Set.Ioc t 1 := fun h => absurd h1.2 (not_le.mpr h.1)
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
      have : (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧ z.1 * z.2 ≤ t})
          = Set.Icc 0 1 := by
        ext y
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc]
        constructor
        · rintro ⟨_, hy, _⟩
          exact hy
        · rintro ⟨hy0, hy1⟩
          refine ⟨⟨h1.1, h1.2.trans ht1⟩, ⟨hy0, hy1⟩, ?_⟩
          have : x * y ≤ x * 1 := mul_le_mul_of_nonneg_left hy1 h1.1
          linarith [h1.2]
      rw [this, Real.volume_Icc]
      simp
    · by_cases h2 : x ∈ Set.Ioc t 1
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
        have hx : 0 < x := ht.trans h2.1
        have : (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧ z.1 * z.2 ≤ t})
            = Set.Icc 0 (t / x) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc]
          constructor
          · rintro ⟨_, ⟨hy0, _⟩, hxy⟩
            refine ⟨hy0, ?_⟩
            rw [le_div_iff₀ hx]
            linarith
          · rintro ⟨hy0, hy⟩
            rw [le_div_iff₀ hx] at hy
            have hy1 : y ≤ 1 := by
              by_contra hc
              have hc' : 1 < y := not_le.mp hc
              nlinarith [h2.1]
            exact ⟨⟨hx.le, h2.2⟩, ⟨hy0, hy1⟩, by linarith⟩
        rw [this, Real.volume_Icc, sub_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
        have : (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧ z.1 * z.2 ≤ t})
            = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_empty_iff_false,
            iff_false]
          rintro ⟨⟨hx0, hx1⟩, _, _⟩
          by_cases hxt : x ≤ t
          · exact h1 ⟨hx0, hxt⟩
          · exact h2 ⟨not_le.mp hxt, hx1⟩
        rw [this, measure_empty]
  rw [lintegral_congr hsl, lintegral_add_left (measurable_const.indicator measurableSet_Icc),
    lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ioc,
    setLIntegral_one, Real.volume_Icc, sub_zero]
  have hint : IntegrableOn (fun x : ℝ => t / x) (Set.Ioc t 1) volume := by
    have hc : ContinuousOn (fun x : ℝ => t / x) (Set.Icc t 1) :=
      continuousOn_const.div continuousOn_id (fun x hx => (ht.trans_le hx.1).ne')
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc t 1)] (fun x : ℝ => t / x) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun x hx => div_nonneg ht.le (ht.trans hx.1).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hval : ∫ x in Set.Ioc t 1, t / x = t * Real.log (1 / t) := by
    rw [← intervalIntegral.integral_of_le ht1]
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht one_pos, one_mul, div_eq_mul_inv,
      one_mul]
  rw [hval, ← ENNReal.ofReal_add ht.le]
  apply mul_nonneg ht.le
  apply Real.log_nonneg
  rw [le_div_iff₀ ht]
  linarith

end OMA.Aux398305

open OMA.Aux398305 in
theorem OMA.solution : type_of% @OMA.S_mo_398305.main :=
  ⟨fun p q t hq ht ht1 => part1 p q t hq ht ht1, fun t ht ht1 => part2 t ht ht1⟩
