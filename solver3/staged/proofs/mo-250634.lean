import OMAStatements.S_mo_250634
import Mathlib

open Filter MeasureTheory Set OMA.S_mo_250634 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250634.main) := by
  intro h
  have hcont : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hper : Function.Periodic (fun t : ℝ => Real.cos (2 * Real.pi * t)) 1 := by
    intro t
    show Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t)
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  obtain ⟨b, hb, hbN⟩ := h _ hcont hper 0
  have hint : ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x)
      (by positivity : (2 * Real.pi) ≠ 0), integral_cos]
    simp
  have hev : ∀ᶠ N in atTop, b N < 1 / 2 := hb.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN1, hN2⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have hae := hbN N hN2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN2
  set δ : ℝ := 1 / (6 * N) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hex : ∃ θ ∈ Ioo 0 δ,
      |rotationAverage (fun t : ℝ => Real.cos (2 * Real.pi * t)) N θ 0
        - ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t)| ≤ b N := by
    by_contra hno
    push Not at hno
    rw [ae_iff] at hae
    have hsub : Ioo 0 δ ⊆ {θ | ¬ |rotationAverage (fun t : ℝ => Real.cos (2 * Real.pi * t)) N θ 0
        - ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t)| ≤ b N} := fun θ hθ => not_le.2 (hno θ hθ)
    have h0 := measure_mono_null hsub hae
    have hsub2 : Ioo 0 δ ⊆ Icc (0 : ℝ) 1 := fun θ hθ => ⟨hθ.1.le, hθ.2.le.trans hδ1⟩
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub2, Real.volume_Ioo,
      ENNReal.ofReal_eq_zero] at h0
    linarith
  obtain ⟨θ, hθ, hle⟩ := hex
  rw [hint, sub_zero] at hle
  have hge : (1 : ℝ) / 2 ≤ rotationAverage (fun t : ℝ => Real.cos (2 * Real.pi * t)) N θ 0 := by
    unfold rotationAverage
    rw [le_div_iff₀ hN']
    have hterm : ∀ j ∈ Finset.range N, (1 : ℝ) / 2 ≤ Real.cos (2 * Real.pi * (0 + j * θ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj.le
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h1 : (j : ℝ) * θ ≤ 1 / 6 := by
        calc (j : ℝ) * θ ≤ N * δ := mul_le_mul hjN hθ.2.le hθ.1.le hN'.le
          _ = 1 / 6 := by rw [hδ]; field_simp
      have h2 : 2 * Real.pi * (0 + j * θ) ≤ Real.pi / 3 := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        linarith
      have h3 : 0 ≤ 2 * Real.pi * (0 + j * θ) := by
        have := mul_nonneg hj0 hθ.1.le
        positivity
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h3 (by linarith [Real.pi_pos]) h2
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have := abs_le.1 hle
  linarith
