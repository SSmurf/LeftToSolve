import OMAStatements.S_mo_362200
import Mathlib

open MeasureTheory OMA.S_mo_362200 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362200.main) := by
  intro H
  have h := H ℝ (fun _ => 1) 1 (Measure.dirac 0) (fun _ => -1) continuous_const
    ⟨1, one_pos, fun _ => le_refl _⟩ one_pos le_rfl (integrable_dirac enorm_lt_top)
    (integrable_const _) (differentiable_const _) ⟨0, le_refl _, fun x y => by simp⟩
  have hL : lipSeminorm (weightedDistance (fun _ : ℝ => (1:ℝ)) 1) (fun _ : ℝ => (-1:ℝ)) = 0 := by
    unfold lipSeminorm
    have : {s : ℝ | ∃ x y : ℝ, x ≠ y ∧
        s = |(fun _ : ℝ => (-1:ℝ)) x - (fun _ : ℝ => (-1:ℝ)) y|
          / weightedDistance (fun _ : ℝ => (1:ℝ)) 1 x y} = {0} := by
      ext s
      constructor
      · rintro ⟨x, y, -, rfl⟩
        simp
      · rintro rfl
        exact ⟨0, 1, zero_ne_one, by simp⟩
    rw [this, csSup_singleton]
  have hD : derivSeminorm (fun _ : ℝ => (1:ℝ)) 1 (fun _ : ℝ => (-1:ℝ)) = 0 := by
    unfold derivSeminorm
    have : {s : ℝ | ∃ x : ℝ, s = ‖fderiv ℝ (fun _ : ℝ => (-1:ℝ)) x‖
        / ((fun _ : ℝ => (1:ℝ)) x) ^ (1:ℝ)} = {0} := by
      ext s
      constructor
      · rintro ⟨x, rfl⟩
        simp
      · rintro rfl
        exact ⟨0, by simp⟩
    rw [this, csSup_singleton]
  have hI : ∫ _ : ℝ, (-1:ℝ) ∂(Measure.dirac (0:ℝ)) = -1 := by simp
  rw [hL, hD, hI] at h
  norm_num at h
