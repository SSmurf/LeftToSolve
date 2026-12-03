import OMAStatements.S_mse_5102549
import Mathlib

open OMA.S_mse_5102549 in
theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hc hper r hr hge
  let g : ℝ → ℝ := fun t => rho (t + Real.pi/2) - rho t
  have hg : Continuous g := (hc.comp (continuous_id.add continuous_const)).sub hc
  have hgs : g (Real.pi/2) = - g 0 := by
    simp only [g]
    rw [show Real.pi/2 + Real.pi/2 = 0 + Real.pi by ring, hper, zero_add]
    ring
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Set.uIcc 0 (Real.pi/2), g t = 0 := by
    have hiv := intermediate_value_uIcc (a := 0) (b := Real.pi/2) hg.continuousOn
    apply hiv
    rw [hgs, Set.mem_uIcc]
    rcases le_total (g 0) 0 with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have h1 : rho (t + Real.pi/2) = rho t := by
    simp only [g] at ht
    linarith
  have h2 : rho (t + Real.pi) = rho t := hper t
  have h3 : rho (t + 3*Real.pi/2) = rho t := by
    rw [show t + 3*Real.pi/2 = (t + Real.pi/2) + Real.pi by ring, hper, h1]
  have c1 : Real.cos (t + Real.pi/2) = - Real.sin t := Real.cos_add_pi_div_two t
  have s1 : Real.sin (t + Real.pi/2) = Real.cos t := Real.sin_add_pi_div_two t
  have c2 : Real.cos (t + Real.pi) = - Real.cos t := Real.cos_add_pi t
  have s2 : Real.sin (t + Real.pi) = - Real.sin t := Real.sin_add_pi t
  have c3 : Real.cos (t + 3*Real.pi/2) = Real.sin t := by
    rw [show t + 3*Real.pi/2 = (t + Real.pi) + Real.pi/2 by ring, Real.cos_add_pi_div_two, s2]
    ring
  have s3 : Real.sin (t + 3*Real.pi/2) = - Real.cos t := by
    rw [show t + 3*Real.pi/2 = (t + Real.pi) + Real.pi/2 by ring, Real.sin_add_pi_div_two, c2]
  have hsc := Real.sin_sq_add_cos_sq t
  have key : sqDist (point rho t) (point rho (t+Real.pi/2)) = 2 * rho t^2 := by
    simp only [point, sqDist, h1, c1, s1]
    linear_combination (2 * rho t^2) * hsc
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [point, quarterTurn, h1, c1, s1]
  · ext <;> simp [point, quarterTurn, h1, h2, c1, s1, c2, s2]
  · ext <;> simp [point, quarterTurn, h2, h3, c2, s2, c3, s3]
  · rw [key]
    nlinarith [pow_le_pow_left₀ hr.le (hge t) 2]
