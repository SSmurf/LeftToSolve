import OMAStatements.S_mo_404188
import Mathlib

open OMA.S_mo_404188 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_404188.main := by
  intro d hd hev z hz
  have hsub : {c : Fin (d + 1) → ℝ | (∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ x, 0 ≤ poly d c x) ∧ (z : EReal) < mf d c} ⊆ {c | c 0 = 0} := by
    rintro c ⟨hbox, hnn, hlt⟩
    show c 0 = 0
    have hp0 : poly d c 0 = c 0 := by
      unfold poly
      rw [Fin.sum_univ_succ]
      simp
    by_contra hne
    have hpos : 0 < poly d c 0 := by
      have h0 := hnn 0
      rw [hp0] at h0 ⊢
      exact lt_of_le_of_ne h0 (Ne.symm hne)
    have h1 : mf d c ≤ ((poly d c 0 : ℝ) : EReal) := iInf₂_le (0 : ℝ) hpos
    have h2 : ((poly d c 0 : ℝ) : EReal) ≤ (z : EReal) := by
      rw [hp0]
      exact_mod_cast (hbox 0).2.trans hz
    exact absurd hlt (not_lt.mpr (h1.trans h2))
  refine measure_mono_null hsub ?_
  rw [volume_pi]
  exact Measure.pi_hyperplane _ 0 0
