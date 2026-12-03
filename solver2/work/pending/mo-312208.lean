import OMAStatements.S_mo_312208
import Mathlib

open Polynomial OMA.S_mo_312208 in
theorem OMA.solution : type_of% @OMA.S_mo_312208.main := by
  intro a r₁ r₂ r₃ r₄
  have key : ∀ b c d e : ℂ, (res a b c d e).discr
      = c^2 * (b*d - 4*a*e)^2 - 4 * (b*d - 4*a*e)^3 + 4 * c^3 * (4*a*c*e - a*d^2 - b^2*e)
        - 27 * (4*a*c*e - a*d^2 - b^2*e)^2
        - 18 * c * (b*d - 4*a*e) * (4*a*c*e - a*d^2 - b^2*e) := by
    intro b c d e
    have hres : res a b c d e
        = (⟨1, -c, b * d - 4 * a * e, 4 * a * c * e - a * d ^ 2 - b ^ 2 * e⟩ : Cubic ℂ).toPoly := by
      unfold res Cubic.toPoly
      simp only [map_one, one_mul, map_neg, neg_mul]
      ring
    have hdeg : (res a b c d e).degree = 3 := by
      rw [hres]
      exact Cubic.degree_of_a_ne_zero one_ne_zero
    rw [discr_of_degree_eq_three hdeg, hres, Cubic.coeff_eq_a, Cubic.coeff_eq_b,
      Cubic.coeff_eq_c, Cubic.coeff_eq_d]
    ring
  rw [key]
  ring
