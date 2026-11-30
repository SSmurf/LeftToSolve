import OMAStatements.S_mo_409573
import Mathlib

namespace OMA.Aux409573

open Filter Topology

/-- An auxiliary function that vanishes identically, by the functional equation. -/
noncomputable def f (z : ℂ) : ℂ :=
  (z - 1) * (z - 2) * riemannZeta z * riemannZeta (3 - z) +
    (2 * (Real.pi : ℂ)) ^ 2 * (riemannZeta (1 - z) * riemannZeta (z - 2))

lemma f_zero_of_not_int (z : ℂ) (hz : ∀ n : ℤ, z ≠ n) : f z = 0 := by
  have hA := riemannZeta_one_sub (s := z) (fun n h => hz (-(n : ℤ)) (by simp [h]))
    (fun h => hz 1 (by simp [h]))
  have hB := riemannZeta_one_sub (s := z - 2)
    (fun n h => hz (2 - (n : ℤ)) (by
      have hz' : z = 2 - (n : ℂ) := by linear_combination h
      simp [hz']))
    (fun h => hz 3 (by
      have hz' : z = 3 := by linear_combination h
      simp [hz']))
  have e1 : (1 : ℂ) - (z - 2) = 3 - z := by ring
  have e2 : (2 * (Real.pi : ℂ)) ^ (-(z - 2)) =
      (2 * (Real.pi : ℂ)) ^ (-z) * (2 * (Real.pi : ℂ)) ^ 2 := by
    have hne : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [show -(z - 2) = -z + 2 by ring, Complex.cpow_add _ _ hne, Complex.cpow_two]
  have e3 : Complex.cos ((Real.pi : ℂ) * (z - 2) / 2) = -Complex.cos ((Real.pi : ℂ) * z / 2) := by
    rw [show (Real.pi : ℂ) * (z - 2) / 2 = (Real.pi : ℂ) * z / 2 - Real.pi by ring,
      Complex.cos_sub_pi]
  have e4 : Complex.Gamma z = (z - 1) * ((z - 2) * Complex.Gamma (z - 2)) := by
    have g1 := Complex.Gamma_add_one (z - 2) (fun h => hz 2 (by
      have hz' : z = 2 := by linear_combination h
      simp [hz']))
    have g2 := Complex.Gamma_add_one (z - 1) (fun h => hz 1 (by
      have hz' : z = 1 := by linear_combination h
      simp [hz']))
    rw [show z - 2 + 1 = z - 1 by ring] at g1
    rw [show z - 1 + 1 = z by ring] at g2
    rw [g2, g1]
  rw [e1, e2, e3] at hB
  unfold f
  rw [hA, hB, e4]
  ring

lemma f_eventually (s : ℂ) (hc : ContinuousAt f s) : f =ᶠ[𝓝 s] fun _ => 0 := by
  have hemb : Topology.IsClosedEmbedding (fun n : ℤ => ((n : ℝ) : ℂ)) :=
    Complex.isometry_ofReal.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real
  have hcl : IsClosed ((fun n : ℤ => ((n : ℝ) : ℂ)) '' {n | ((n : ℝ) : ℂ) ≠ s}) :=
    hemb.isClosedMap _ (isClosed_discrete _)
  have hmem : ((fun n : ℤ => ((n : ℝ) : ℂ)) '' {n | ((n : ℝ) : ℂ) ≠ s})ᶜ ∈ 𝓝 s := by
    apply hcl.isOpen_compl.mem_nhds
    rintro ⟨n, hn, hns⟩
    exact hn hns
  have hpunct : ∀ᶠ z in 𝓝 s, z ≠ s → f z = 0 := by
    filter_upwards [hmem] with z hz hzs
    apply f_zero_of_not_int
    intro n hn
    apply hz
    refine ⟨n, ?_, ?_⟩
    · intro h
      apply hzs
      rw [hn, ← h]
      simp
    · rw [hn]
      simp
  have hfs : f s = 0 := by
    have h1 : Tendsto f (𝓝[≠] s) (𝓝 (f s)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto f (𝓝[≠] s) (𝓝 0) := by
      apply Tendsto.congr' _ tendsto_const_nhds
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hpunct] with z hz hzs
      exact (hz hzs).symm
    exact tendsto_nhds_unique h1 h2
  filter_upwards [hpunct] with z hz
  by_cases hzs : z = s
  · rw [hzs, hfs]
  · exact hz hzs

end OMA.Aux409573

open OMA.Aux409573 in
theorem OMA.solution : type_of% @OMA.S_mo_409573.main := by
  intro s hs0 hs1 hs2 hs3 ha hd hc hb
  have hA : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs1).hasDerivAt
  have hB : HasDerivAt (fun z => riemannZeta (3 - z)) (deriv riemannZeta (3 - s) * (-1)) s :=
    HasDerivAt.comp s (differentiableAt_riemannZeta (by
      intro h
      apply hs2
      linear_combination -h)).hasDerivAt ((hasDerivAt_id s).const_sub 3)
  have hC : HasDerivAt (fun z => riemannZeta (1 - z)) (deriv riemannZeta (1 - s) * (-1)) s :=
    HasDerivAt.comp s (differentiableAt_riemannZeta (by
      intro h
      apply hs0
      linear_combination -h)).hasDerivAt ((hasDerivAt_id s).const_sub 1)
  have hD : HasDerivAt (fun z => riemannZeta (z - 2)) (deriv riemannZeta (s - 2) * 1) s :=
    HasDerivAt.comp s (differentiableAt_riemannZeta (by
      intro h
      apply hs3
      linear_combination h)).hasDerivAt ((hasDerivAt_id s).sub_const 2)
  have hP : HasDerivAt (fun z : ℂ => (z - 1) * (z - 2)) (1 * (s - 2) + (s - 1) * 1) s :=
    ((hasDerivAt_id s).sub_const 1).mul ((hasDerivAt_id s).sub_const 2)
  have hf : HasDerivAt f
      ((2 * s - 3) * riemannZeta s * riemannZeta (3 - s)
        + (s - 1) * (s - 2) * (deriv riemannZeta s * riemannZeta (3 - s)
            - riemannZeta s * deriv riemannZeta (3 - s))
        + (2 * (Real.pi : ℂ)) ^ 2 * (-(deriv riemannZeta (1 - s)) * riemannZeta (s - 2)
            + riemannZeta (1 - s) * deriv riemannZeta (s - 2))) s := by
    have h0 := ((hP.mul hA).mul hB).add ((hC.mul hD).const_mul ((2 * (Real.pi : ℂ)) ^ 2))
    exact HasDerivAt.congr_deriv (f := f) h0 (by simp only [Pi.mul_apply]; ring)
  have hev := f_eventually s hf.continuousAt
  have E1 : (s - 1) * (s - 2) * riemannZeta s * riemannZeta (3 - s) +
      (2 * (Real.pi : ℂ)) ^ 2 * (riemannZeta (1 - s) * riemannZeta (s - 2)) = 0 :=
    hev.self_of_nhds
  have hd0 : deriv f s = 0 := by
    rw [hev.deriv_eq]
    simp
  have E2 := hf.deriv.symm.trans hd0
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have h2 : s - 2 ≠ 0 := sub_ne_zero.2 hs2
  unfold OMA.S_mo_409573.z
  generalize deriv riemannZeta s = a' at *
  generalize deriv riemannZeta (3 - s) = b' at *
  generalize deriv riemannZeta (1 - s) = c' at *
  generalize deriv riemannZeta (s - 2) = d' at *
  generalize riemannZeta s = a at *
  generalize riemannZeta (3 - s) = b at *
  generalize riemannZeta (1 - s) = c at *
  generalize riemannZeta (s - 2) = d at *
  have hQ : c * d * ((2 * s - 3) * a * b) + c * d * ((s - 1) * (s - 2) * (a' * b - a * b'))
      + (s - 1) * (s - 2) * a * b * (c' * d - c * d') = 0 := by
    linear_combination (c * d) * E2 - (-c' * d + c * d') * E1
  have hexp : (a' / a - d' / d + c' / c - b' / b + 1 / (s - 1) + 1 / (s - 2)) *
      ((s - 1) * (s - 2) * a * b * c * d) =
      c * d * ((2 * s - 3) * a * b) + c * d * ((s - 1) * (s - 2) * (a' * b - a * b'))
      + (s - 1) * (s - 2) * a * b * (c' * d - c * d') := by
    field_simp
    ring
  rcases mul_eq_zero.1 (hexp.trans hQ) with h | h
  · exact h
  · exfalso
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) ha) hb) hc) hd) h
