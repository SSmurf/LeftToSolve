import OMAStatements.S_oeis_a213340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a213340.main := by
  intro k t
  have h1 : 0 < OMA.S_oeis_a213340.esValue k t := by
    unfold OMA.S_oeis_a213340.esValue; positivity
  have h2 : 0 < OMA.S_oeis_a213340.middleFactor k t := by
    unfold OMA.S_oeis_a213340.middleFactor; positivity
  refine ⟨h1, h2, ?_⟩
  have e1 : (OMA.S_oeis_a213340.esValue k t : ℚ) = 5 + 8 * t + 12 * k + 16 * k * t := by
    unfold OMA.S_oeis_a213340.esValue; push_cast; ring
  have e2 : (OMA.S_oeis_a213340.middleFactor k t : ℚ) = 2 + 3 * t + 3 * k + 4 * k * t := by
    unfold OMA.S_oeis_a213340.middleFactor; push_cast; ring
  have p1 : (0 : ℚ) < OMA.S_oeis_a213340.esValue k t := by exact_mod_cast h1
  have p2 : (0 : ℚ) < OMA.S_oeis_a213340.middleFactor k t := by exact_mod_cast h2
  have p3 : (0 : ℚ) < 2 * k + 1 := by positivity
  rw [e1, e2] at *
  field_simp
  ring
