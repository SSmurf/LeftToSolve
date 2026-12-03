import OMAStatements.S_mo_376888
import Mathlib

open MeasureTheory OMA.S_mo_376888 in
theorem OMA.solution : type_of% @OMA.S_mo_376888.main := by
  have hz : (fun x : ℝ => |x|) ⁻¹' {0} = {0} := by
    ext x; simp
  refine ⟨fun x => |x|, ⟨1, ?_⟩, ?_, ?_, 1, zero_le_one, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_abs_sub_abs_le_abs_sub x y
  · rw [ae_iff]
    apply measure_mono_null (t := {0}) _ (by simp)
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    by_contra hne
    apply hx
    have hx0 : x ≠ 0 := hne
    rcases lt_or_gt_of_ne hx0 with h | h
    · have : deriv (fun x : ℝ => |x|) x = -1 := deriv_abs_neg h
      rw [this]; norm_num
    · have : deriv (fun x : ℝ => |x|) x = 1 := deriv_abs_pos h
      rw [this]; norm_num
  · rw [hz]; exact isCompact_singleton
  · rintro ⟨f, g, hf, hg, -, -, -, hfg⟩
    have m1 : (1:ℝ) ∈ (fun x : ℝ => |x|) ⁻¹' {1} := by simp
    have m2 : (-1:ℝ) ∈ (fun x : ℝ => |x|) ⁻¹' {1} := by simp
    have g1 := hg m1
    have g2 := hg m2
    rw [hz, Set.mem_singleton_iff] at g1 g2
    have e1 := hfg m1
    have e2 := hfg m2
    rw [g1] at e1
    rw [g2] at e2
    linarith
