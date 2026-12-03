import OMAStatements.S_mo_496006
import Mathlib

open OMA.S_mo_496006 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496006.main) := by
  intro h
  have h3 := (h 1 one_pos odd_one).2.2 (1 / 2) 1 (Or.inl rfl)
  have hg : g 1 (1 / 2) = ((1 : ℤ) : ℝ) := by
    show Matrix.det (cosineMatrix 1 (1 / 2) : Matrix (Fin 1) (Fin 1) ℝ)
      * Matrix.det (sineMatrix 1 (1 / 2) : Matrix (Fin 0) (Fin 0) ℝ) = ((1 : ℤ) : ℝ)
    rw [Matrix.det_fin_one, Matrix.det_fin_zero]
    simp [cosineMatrix]
  obtain ⟨k, hk, -⟩ := h3.mp hg
  have h1 : (1 : ℝ) = 2 * k := by linarith
  have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
  omega
