import OMAStatements.S_mo_390251
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  have hred : OMA.S_mo_390251.ReduciblePoly ((X - C 1) * (X - C (-1)) : ℚ[X]) :=
    ⟨X - C 1, X - C (-1), not_isUnit_X_sub_C 1, not_isUnit_X_sub_C (-1), rfl⟩
  have hirr := h _ hred
  have e : ((X - C 1) * (X - C (-1)) + 1 : ℚ[X]) = X * X := by
    simp only [map_neg, map_one]; ring
  rw [e] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h1 | h1 <;> exact not_isUnit_X h1
