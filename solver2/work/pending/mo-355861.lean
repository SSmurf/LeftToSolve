import OMAStatements.S_mo_355861
import Mathlib

namespace OMA.Aux355861
open MeasureTheory OMA.S_mo_355861

noncomputable def fl (z : ℂ) : ℤ × ℤ := (⌊z.re⌋, ⌊z.im⌋)

theorem fl_meas : Measurable fl :=
  (Int.measurable_floor.comp Complex.measurable_re).prodMk
    (Int.measurable_floor.comp Complex.measurable_im)

theorem vol_cell (p : ℤ × ℤ) : volume (fl ⁻¹' {p}) = 1 := by
  have h : fl ⁻¹' {p} = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico (p.1 : ℝ) (p.1 + 1) ×ˢ Set.Ico (p.2 : ℝ) (p.2 + 1)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, fl, Prod.ext_iff, Int.floor_eq_iff,
      Set.mem_prod, Set.mem_Ico, Complex.measurableEquivRealProd_apply]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

noncomputable def S (R : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-⌈R⌉) ⌈R⌉ ×ˢ Finset.Icc (-⌈R⌉) ⌈R⌉).filter
    (fun p : ℤ × ℤ => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2)

theorem vol_S (R : ℝ) : volume (fl ⁻¹' (S R : Set (ℤ × ℤ))) = (S R).card := by
  have e : fl ⁻¹' (S R : Set (ℤ × ℤ)) = ⋃ p ∈ S R, fl ⁻¹' {p} := by
    ext z; simp
  rw [e, measure_biUnion_finset
    (fun p _ q _ hpq => Disjoint.preimage _ (Set.disjoint_singleton.2 hpq))
    (fun p _ => fl_meas (measurableSet_singleton p))]
  simp [vol_cell]

noncomputable def cen (z : ℂ) : ℂ := ⟨(⌊z.re⌋ : ℝ), (⌊z.im⌋ : ℝ)⟩

theorem dist_cell (z : ℂ) : ‖z - cen z‖ ≤ 2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := Int.floor_le z.re
  have h2 := Int.lt_floor_add_one z.re
  have h3 := Int.floor_le z.im
  have h4 := Int.lt_floor_add_one z.im
  have a1 : |(z - cen z).re| ≤ 1 := by
    rw [Complex.sub_re]
    show |z.re - (⌊z.re⌋ : ℝ)| ≤ 1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |(z - cen z).im| ≤ 1 := by
    rw [Complex.sub_im]
    show |z.im - (⌊z.im⌋ : ℝ)| ≤ 1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith

theorem cen_sq (z : ℂ) : ‖cen z‖ ^ 2 = (⌊z.re⌋ : ℝ) ^ 2 + (⌊z.im⌋ : ℝ) ^ 2 := by
  rw [Complex.sq_norm, cen, Complex.normSq_mk]; ring

theorem upper_sub (R : ℝ) (hR : 0 ≤ R) :
    fl ⁻¹' (S R : Set (ℤ × ℤ)) ⊆ Metric.closedBall (0 : ℂ) (R + 2) := by
  intro z hz
  have hp : fl z ∈ S R := hz
  have hsq : (⌊z.re⌋ : ℝ) ^ 2 + (⌊z.im⌋ : ℝ) ^ 2 ≤ R ^ 2 := (Finset.mem_filter.1 hp).2
  rw [← cen_sq] at hsq
  have hw : ‖cen z‖ ≤ R := by nlinarith [norm_nonneg (cen z)]
  rw [mem_closedBall_zero_iff]
  have := norm_le_norm_add_norm_sub' z (cen z)
  linarith [dist_cell z]

theorem lower_sub (R : ℝ) :
    Metric.closedBall (0 : ℂ) (R - 2) ⊆ fl ⁻¹' (S R : Set (ℤ × ℤ)) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  have h1 := norm_le_norm_add_norm_sub' (cen z) z
  rw [norm_sub_rev] at h1
  have hw : ‖cen z‖ ≤ R := by linarith [dist_cell z]
  have hsq : ‖cen z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [cen_sq] at hsq
  have hre : |(⌊z.re⌋ : ℝ)| ≤ R := (Complex.abs_re_le_norm (cen z)).trans hw
  have him : |(⌊z.im⌋ : ℝ)| ≤ R := (Complex.abs_im_le_norm (cen z)).trans hw
  have hc := Int.le_ceil R
  have b1 : (⌊z.re⌋ : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith [(abs_le.1 hre).2]
  have b2 : (-(⌈R⌉ : ℤ) : ℝ) ≤ (⌊z.re⌋ : ℝ) := by push_cast; linarith [(abs_le.1 hre).1]
  have b3 : (⌊z.im⌋ : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith [(abs_le.1 him).2]
  have b4 : (-(⌈R⌉ : ℤ) : ℝ) ≤ (⌊z.im⌋ : ℝ) := by push_cast; linarith [(abs_le.1 him).1]
  show fl z ∈ S R
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩, hsq⟩
  · exact_mod_cast b2
  · exact_mod_cast b1
  · exact_mod_cast b4
  · exact_mod_cast b3

theorem card_le (R : ℝ) (hR : 0 ≤ R) : ((S R).card : ℝ) ≤ (R + 2) ^ 2 * Real.pi := by
  have h := measure_mono (μ := volume) (upper_sub R hR)
  rw [vol_S, Complex.volume_closedBall] at h
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)] at h2
  simpa using h2

theorem le_card (R : ℝ) (hR : 2 ≤ R) : (R - 2) ^ 2 * Real.pi ≤ ((S R).card : ℝ) := by
  have h := measure_mono (μ := volume) (lower_sub R)
  rw [vol_S, Complex.volume_closedBall] at h
  have h2 := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)] at h2
  simpa using h2

end OMA.Aux355861

open OMA.Aux355861 OMA.S_mo_355861 in
theorem OMA.solution : type_of% @OMA.S_mo_355861.main := by
  refine ⟨8 * Real.pi, fun R hR => ?_⟩
  have hpi := Real.pi_pos
  have hc : (latticeCount R : ℝ) = ((S R).card : ℝ) := rfl
  rw [hc]
  have hu := card_le R (by linarith)
  have hl : (R ^ 2 - 4 * R) * Real.pi ≤ ((S R).card : ℝ) := by
    rcases le_or_gt 2 R with h | h
    · have := le_card R h
      nlinarith
    · have h0 : (0 : ℝ) ≤ ((S R).card : ℝ) := Nat.cast_nonneg _
      nlinarith
  rw [abs_le]
  constructor <;> nlinarith
