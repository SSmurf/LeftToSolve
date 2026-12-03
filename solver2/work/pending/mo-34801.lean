import OMAStatements.S_mo_34801
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_34801.main := by
  intro F _ _ u σ
  apply Quotient.sound
  show (Complex.log _).re = ((Real.log _ : ℝ) : ℂ).re
  rw [Complex.log_re, Complex.ofReal_re]
  rfl
