import OMAStatements.S_mo_436138
import Mathlib

open OMA.S_mo_436138 in
theorem OMA.solution : type_of% @OMA.S_mo_436138.main := by
  rintro ⟨a, b⟩ hz w
  have hp0 : ∀ x y : ℝ, 0 ≤ p x y := fun x y => by unfold p; positivity
  have hz1 : IsLocalMin (fun w : ℝ × ℝ => p w.1 w.2) ((fun t : ℝ => ((a + t, b) : ℝ × ℝ)) 0) := by
    simpa using hz
  have hz2 : IsLocalMin (fun w : ℝ × ℝ => p w.1 w.2) ((fun t : ℝ => ((a, b + t) : ℝ × ℝ)) 0) := by
    simpa using hz
  have hg : IsLocalMin (fun t : ℝ => ((a + t)^2 - 1)^2 + 4 * (a + t)^2 * b^2 + b^4) 0 :=
    IsLocalMin.comp_continuous (g := fun t : ℝ => ((a + t, b) : ℝ × ℝ)) (b := 0) hz1 (by fun_prop)
  have hh : IsLocalMin (fun t : ℝ => (a^2 - 1)^2 + 4 * a^2 * (b + t)^2 + (b + t)^4) 0 :=
    IsLocalMin.comp_continuous (g := fun t : ℝ => ((a, b + t) : ℝ × ℝ)) (b := 0) hz2 (by fun_prop)
  have d1 : HasDerivAt (fun t : ℝ => a + t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add a
  have d2 : HasDerivAt (fun t : ℝ => b + t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add b
  have dg : HasDerivAt (fun t : ℝ => ((a + t)^2 - 1)^2 + 4 * (a + t)^2 * b^2 + b^4)
      (4*a*(a^2-1) + 8*a*b^2) 0 :=
    HasDerivAt.congr_deriv (f := fun t : ℝ => ((a + t)^2 - 1)^2 + 4 * (a + t)^2 * b^2 + b^4)
      ((((d1.pow 2).sub_const 1).pow 2).add (((d1.pow 2).const_mul 4).mul_const (b^2))
        |>.add_const (b^4)) (by simp; ring)
  have dh : HasDerivAt (fun t : ℝ => (a^2 - 1)^2 + 4 * a^2 * (b + t)^2 + (b + t)^4)
      (8*a^2*b + 4*b^3) 0 :=
    HasDerivAt.congr_deriv (f := fun t : ℝ => (a^2 - 1)^2 + 4 * a^2 * (b + t)^2 + (b + t)^4)
      ((((d2.pow 2).const_mul (4 * a^2)).const_add ((a^2 - 1)^2)).add (d2.pow 4))
      (by simp; ring)
  have e1 : 4*a*(a^2-1) + 8*a*b^2 = 0 := by
    rw [← dg.deriv]; exact hg.deriv_eq_zero
  have e2 : 8*a^2*b + 4*b^3 = 0 := by
    rw [← dh.deriv]; exact hh.deriv_eq_zero
  have hb : b = 0 := by
    by_contra hb
    have h1 : 0 < b^2 := by positivity
    have h2 : b * (8*a^2 + 4*b^2) = 0 := by linear_combination e2
    rcases mul_eq_zero.mp h2 with h | h
    · exact hb h
    · nlinarith [sq_nonneg a]
  subst hb
  have h3 : a * (a^2 - 1) = 0 := by linear_combination e1 / 4
  rcases mul_eq_zero.mp h3 with ha | ha
  · exfalso
    subst ha
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hg
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (ε/2) 1 := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact lt_min (by positivity) one_pos
    have ht1 : t ≤ 1 := by rw [ht]; exact min_le_right _ _
    have htε : t < ε := by
      have := min_le_left (ε/2) 1
      rw [← ht] at this
      linarith
    have hd : dist t 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε
    have h := hball hd
    have h' : (((0:ℝ) + 0)^2 - 1)^2 + 4 * ((0:ℝ) + 0)^2 * (0:ℝ)^2 + (0:ℝ)^4
        ≤ (((0:ℝ) + t)^2 - 1)^2 + 4 * ((0:ℝ) + t)^2 * (0:ℝ)^2 + (0:ℝ)^4 := h
    have h4 : 0 < t^2 := by positivity
    have h5 : t^2 ≤ 1 := by nlinarith
    nlinarith [mul_pos h4 (by linarith : (0:ℝ) < 2 - t^2)]
  · have hz0 : p a 0 = 0 := by
      unfold p
      have : a^2 = 1 := by linarith
      rw [this]
      ring
    show p a 0 ≤ p w.1 w.2
    rw [hz0]
    exact hp0 _ _
