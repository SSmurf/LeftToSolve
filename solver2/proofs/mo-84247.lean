import OMAStatements.S_mo_84247
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_84247.main := by
  have hd : HasDerivAt (fun z : ℂ => 2 - (2:ℂ) ^ z) (-((2:ℂ)^(1:ℂ) * Complex.log 2))
      (((1:ℝ)):ℂ) := by
    rw [Complex.ofReal_one]
    have h1 := (hasDerivAt_id (1:ℂ)).const_cpow (c := 2) (Or.inl two_ne_zero)
    exact (h1.const_sub 2).congr_deriv (by simp)
  have hdR : HasDerivAt (fun s : ℝ => 2 - (2:ℂ) ^ (s:ℂ)) (-((2:ℂ)^(1:ℂ) * Complex.log 2)) 1 :=
    hd.comp_ofReal
  have hof : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro h
      apply hs
      have : (s:ℂ) = ((1:ℝ):ℂ) := by rw [Complex.ofReal_one]; exact h
      exact Complex.ofReal_injective this
  have hz := riemannZeta_residue_one.comp hof
  have hprod := hz.mul (hasDerivAt_iff_tendsto_slope.mp hdR)
  have hl : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  have hval : (1:ℂ) * (-((2:ℂ)^(1:ℂ) * Complex.log 2)) = (-2 : ℂ) * (Real.log 2 : ℂ) := by
    rw [Complex.cpow_one, one_mul, hl]
    ring
  rw [← hval]
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : (s:ℂ) - 1 ≠ 0 := by
    intro h
    apply hs
    have h' : (s:ℂ) = ((1:ℝ):ℂ) := by rw [Complex.ofReal_one]; exact sub_eq_zero.mp h
    exact Complex.ofReal_injective h'
  simp only [Function.comp_apply, slope, vsub_eq_sub, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.cpow_eq_pow]
  field_simp
  simp
