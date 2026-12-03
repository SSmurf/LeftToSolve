import OMAStatements.S_mo_90824
import Mathlib

open OMA.S_mo_90824 in
theorem OMA.solution : type_of% @OMA.S_mo_90824.main := by
  have hmem : (1 / 2 : ℝ) ∈ {r : ℝ | ∃ p : Fin 4 → ℝ × ℝ,
      IsConvexQuad p ∧ r = maxTri p / area4 p} := by
    refine ⟨![(0, 0), (1, 0), (1, 1), (0, 1)], ?_, ?_⟩
    · simp [IsConvexQuad, cross]
    · simp [maxTri, triArea, area4, cross]
  have hlb : (1 / 2 : ℝ) ∈ lowerBounds {r : ℝ | ∃ p : Fin 4 → ℝ × ℝ,
      IsConvexQuad p ∧ r = maxTri p / area4 p} := by
    rintro r ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
    have e1 : area4 p = (cross (p 0) (p 1) (p 2) + cross (p 2) (p 3) (p 0)) / 2 := by
      simp only [area4, cross]
      ring
    have e2 : cross (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) := by
      simp only [cross]
      ring
    have t1 : triArea (p 0) (p 1) (p 2) = cross (p 0) (p 1) (p 2) / 2 := by
      rw [triArea, abs_of_pos h1]
    have t2 : triArea (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) / 2 := by
      rw [triArea, e2, abs_of_pos h3]
    have m1 : triArea (p 0) (p 1) (p 2) ≤ maxTri p := le_max_of_le_left (le_max_left _ _)
    have m2 : triArea (p 0) (p 2) (p 3) ≤ maxTri p := le_max_of_le_right (le_max_left _ _)
    have hpos : 0 < area4 p := by
      rw [e1]
      linarith
    rw [le_div_iff₀ hpos]
    linarith
  exact IsLeast.csInf_eq ⟨hmem, hlb⟩
