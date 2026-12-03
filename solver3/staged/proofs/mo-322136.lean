import OMAStatements.S_mo_322136
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_322136.main := by
  intro n hn
  have hmp : MeasurePreserving (fun y : AddCircle (1:ℝ) => n • y) volume volume := by
    rcases lt_or_ge 1 |n| with h | h
    · exact (AddCircle.ergodic_zsmul h).toMeasurePreserving
    · have h1 : |n| = 1 := by
        have := abs_pos.2 hn
        omega
      rcases (abs_eq (by norm_num)).1 h1 with rfl | rfl
      · have e : (fun y : AddCircle (1:ℝ) => (1:ℤ) • y) = id := by
          funext y
          simp
        rw [e]
        exact MeasurePreserving.id _
      · have e : (fun y : AddCircle (1:ℝ) => (-1:ℤ) • y) = Neg.neg := by
          funext y
          simp
        rw [e]
        exact Measure.measurePreserving_neg _
  have hfun : (fun x : AddCircle (1:ℝ) => ((AddCircle.toCircle x ^ n : Circle) : ℂ)) =
      (fun x : AddCircle (1:ℝ) => ((AddCircle.toCircle x : Circle) : ℂ)) ∘ (fun y => n • y) := by
    funext x
    simp [AddCircle.toCircle_zsmul]
  have hmeas : Measurable (fun x : AddCircle (1:ℝ) => ((AddCircle.toCircle x : Circle) : ℂ)) :=
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable
  rw [hfun, ← Measure.map_map hmeas hmp.measurable, hmp.map_eq]
