import OMAStatements.S_mo_435361
import Mathlib

namespace OMA.Aux435361

open MeasureTheory Real

lemma expand (C : Set (ℝ × ℝ)) (hb : Bornology.IsBounded C) (p : ℝ × ℝ) (c s : ℝ) :
    ∫ x in C, ((x.2 - p.2) * c - (x.1 - p.1) * s) ^ 2 =
      c ^ 2 * (∫ x in C, (x.2 - p.2) ^ 2) - 2 * c * s * (∫ x in C, (x.1 - p.1) * (x.2 - p.2)) +
        s ^ 2 * (∫ x in C, (x.1 - p.1) ^ 2) := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : ℝ × ℝ)
  have hint : ∀ f : ℝ × ℝ → ℝ, Continuous f → IntegrableOn f C volume := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ × ℝ) r)).mono_set hr
  have h1 := hint (fun x => (x.2 - p.2) ^ 2) (by fun_prop)
  have h2 := hint (fun x => (x.1 - p.1) * (x.2 - p.2)) (by fun_prop)
  have h3 := hint (fun x => (x.1 - p.1) ^ 2) (by fun_prop)
  have e : (fun x : ℝ × ℝ => ((x.2 - p.2) * c - (x.1 - p.1) * s) ^ 2) =
      fun x => c ^ 2 * (x.2 - p.2) ^ 2 - 2 * c * s * ((x.1 - p.1) * (x.2 - p.2)) +
        s ^ 2 * (x.1 - p.1) ^ 2 := by
    funext x
    ring
  rw [e]
  have i1 : IntegrableOn (fun x : ℝ × ℝ => c ^ 2 * (x.2 - p.2) ^ 2) C volume := h1.const_mul _
  have i2 : IntegrableOn (fun x : ℝ × ℝ => 2 * c * s * ((x.1 - p.1) * (x.2 - p.2))) C volume :=
    h2.const_mul _
  have i3 : IntegrableOn (fun x : ℝ × ℝ => s ^ 2 * (x.1 - p.1) ^ 2) C volume := h3.const_mul _
  have s1 : ∫ x in C, (c ^ 2 * (x.2 - p.2) ^ 2 - 2 * c * s * ((x.1 - p.1) * (x.2 - p.2)) +
      s ^ 2 * (x.1 - p.1) ^ 2) =
      (∫ x in C, (c ^ 2 * (x.2 - p.2) ^ 2 - 2 * c * s * ((x.1 - p.1) * (x.2 - p.2)))) +
      ∫ x in C, s ^ 2 * (x.1 - p.1) ^ 2 := integral_add (i1.sub i2) i3
  have s2 : ∫ x in C, (c ^ 2 * (x.2 - p.2) ^ 2 - 2 * c * s * ((x.1 - p.1) * (x.2 - p.2))) =
      (∫ x in C, c ^ 2 * (x.2 - p.2) ^ 2) - ∫ x in C, 2 * c * s * ((x.1 - p.1) * (x.2 - p.2)) :=
    integral_sub i1 i2
  rw [s1, s2, integral_const_mul, integral_const_mul, integral_const_mul]

end OMA.Aux435361

open OMA.Aux435361 Real in
theorem OMA.solution : type_of% @OMA.S_mo_435361.main := by
  intro C _ hb p _
  have hJ : ∃ θ : ℝ, cos (2 * θ) * ((∫ x in C, (x.2 - p.2) ^ 2) - ∫ x in C, (x.1 - p.1) ^ 2) -
      2 * sin (2 * θ) * (∫ x in C, (x.1 - p.1) * (x.2 - p.2)) = 0 := by
    have hc : ContinuousOn (fun θ : ℝ =>
        cos (2 * θ) * ((∫ x in C, (x.2 - p.2) ^ 2) - ∫ x in C, (x.1 - p.1) ^ 2) -
        2 * sin (2 * θ) * (∫ x in C, (x.1 - p.1) * (x.2 - p.2))) (Set.Icc 0 (π / 2)) := by
      apply Continuous.continuousOn
      fun_prop
    have hpi : (0 : ℝ) ≤ π / 2 := by positivity
    have v0 : cos (2 * 0) * ((∫ x in C, (x.2 - p.2) ^ 2) - ∫ x in C, (x.1 - p.1) ^ 2) -
        2 * sin (2 * 0) * (∫ x in C, (x.1 - p.1) * (x.2 - p.2)) =
        (∫ x in C, (x.2 - p.2) ^ 2) - ∫ x in C, (x.1 - p.1) ^ 2 := by
      simp
    have v1 : cos (2 * (π / 2)) * ((∫ x in C, (x.2 - p.2) ^ 2) - ∫ x in C, (x.1 - p.1) ^ 2) -
        2 * sin (2 * (π / 2)) * (∫ x in C, (x.1 - p.1) * (x.2 - p.2)) =
        -((∫ x in C, (x.2 - p.2) ^ 2) - ∫ x in C, (x.1 - p.1) ^ 2) := by
      rw [show 2 * (π / 2) = π by ring]
      simp
    rcases le_total ((∫ x in C, (x.2 - p.2) ^ 2) - ∫ x in C, (x.1 - p.1) ^ 2) 0 with h | h
    · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hpi hc
        (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [v0]; exact h, by rw [v1]; linarith⟩)
      exact ⟨θ, hθ⟩
    · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' hpi hc
        (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [v1]; linarith, by rw [v0]; exact h⟩)
      exact ⟨θ, hθ⟩
  obtain ⟨θ, hθ⟩ := hJ
  refine ⟨θ, ?_⟩
  rw [expand C hb p (cos θ) (sin θ), expand C hb p (cos (θ + π / 2)) (sin (θ + π / 2)),
    cos_add_pi_div_two, sin_add_pi_div_two]
  rw [cos_two_mul, sin_two_mul] at hθ
  have h3 := sin_sq_add_cos_sq θ
  linear_combination hθ - ((∫ x in C, (x.2 - p.2) ^ 2) - ∫ x in C, (x.1 - p.1) ^ 2) * h3
