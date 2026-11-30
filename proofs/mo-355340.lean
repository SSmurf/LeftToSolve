import OMAStatements.S_mo_355340
import Mathlib

open OMA.S_mo_355340 in
theorem OMA.solution : type_of% @OMA.S_mo_355340.main := by
  intro n A
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, ne_eq, not_not,
    ← LinearMap.isUnit_iff_ker_eq_bot]
  constructor
  · intro h
    have h2 := h.map (LinearMap.toMatrixAlgEquiv' (R := ℝ) (n := Fin n))
    simpa using h2
  · intro h
    exact h.map (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin n))
