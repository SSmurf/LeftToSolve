import OMAStatements.S_mo_408565
import Mathlib

open OMA.S_mo_408565 in
theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have hV : ∀ r, V r = max (min r 1) 0 := by
    intro r
    unfold V
    have hset : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
      ext x
      simp only [Set.mem_Ioo, lt_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩
        exact ⟨⟨h1, h2⟩, h3⟩
    rw [hset, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal']
  refine ⟨hV, ?_⟩
  intro hd
  have hneg : DifferentiableAt ℝ (fun r : ℝ => -r) 0 := by fun_prop
  have hd' : DifferentiableAt ℝ V ((fun r : ℝ => -r) 0) := by simpa using hd
  have hcomp : DifferentiableAt ℝ (fun r => V (-r)) 0 := DifferentiableAt.comp (g := V) (f := fun r : ℝ => -r) (0 : ℝ) hd' hneg
  have hd2 : DifferentiableAt ℝ (fun r => V r + V (-r)) 0 := hd.add hcomp
  have heq : (fun r => V r + V (-r)) =ᶠ[nhds 0] fun r => |r| := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with r hr
    rw [hV, hV]
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h, min_eq_left hr.2.le, max_eq_left h, min_eq_left (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos h, min_eq_left hr.2.le, max_eq_right h, min_eq_left (by linarith [hr.1]),
        max_eq_left (by linarith)]
      ring
  exact not_differentiableAt_abs_zero (hd2.congr_of_eventuallyEq heq.symm)
