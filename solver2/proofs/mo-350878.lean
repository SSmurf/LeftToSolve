import OMAStatements.S_mo_350878
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := by
  intro h
  have h1 := (h ℂ (0 : ℂ →L[ℂ] ℂ)).mpr (by
    intro z v hv he
    have hz : z • v = 0 := by
      rw [← he]
      simp
    rcases smul_eq_zero.mp hz with h0 | h0
    · rw [h0]
      simp
    · exact absurd h0 hv) 1 one_pos
  simp at h1
