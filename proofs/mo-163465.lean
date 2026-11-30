import OMAStatements.S_mo_163465
import Mathlib

open MeasureTheory OMA.S_mo_163465 in
theorem OMA.solution : type_of% @OMA.S_mo_163465.main := by
  intro P _ hnn hx hx2 hm t ht
  have hsq : ∀ c : ℝ, Integrable (fun x : ℝ => (x - c)^2) P := by
    intro c
    have := (hx2.sub (hx.const_mul (2*c))).add (integrable_const (c^2))
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    show x^2 - 2*c*x + c^2 = (x-c)^2
    ring
  have hind : Integrable (Set.indicator (Set.Ici t) (fun x : ℝ => x)) P :=
    hx.indicator measurableSet_Ici
  have hI : ∫ x in Set.Ici t, x ∂P = ∫ x, Set.indicator (Set.Ici t) (fun x : ℝ => x) x ∂P :=
    (integral_indicator measurableSet_Ici).symm
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ x in Set.Ici t, x ∂P := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by
    rw [hIdef]
    exact integral_nonneg_of_ae (ae_restrict_of_ae hnn)
  have hI1 : I ≤ mean P := by
    rw [hIdef]; exact setIntegral_le_integral hx hnn
  unfold tailShare
  rw [← hIdef]
  refine ⟨⟨div_nonneg hI0 hm.le, (div_le_one hm).mpr hI1⟩, ?_, ?_⟩
  · intro a ha hat
    have hta : 0 < (t - a)^2 := by
      have : 0 < t - a := by linarith
      positivity
    have key : I ≤ t/(t-a)^2 * secondAbout P a := by
      unfold secondAbout
      rw [hIdef, hI, ← integral_const_mul]
      apply integral_mono hind ((hsq a).const_mul _)
      intro x
      show Set.indicator (Set.Ici t) (fun x : ℝ => x) x ≤ t/(t-a)^2 * (x-a)^2
      by_cases hxt : x ∈ Set.Ici t
      · rw [Set.indicator_of_mem hxt, div_mul_eq_mul_div, le_div_iff₀ hta]
        have hxt' : t ≤ x := hxt
        have h1 : 0 ≤ t*x - a^2 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hxt') h1]
      · rw [Set.indicator_of_notMem hxt]
        exact mul_nonneg (div_nonneg ht (sq_nonneg _)) (sq_nonneg _)
    have h' := div_le_div_of_nonneg_right key hm.le
    have e2 : (t/(t-a)^2 * secondAbout P a)/mean P
        = t * secondAbout P a/((t-a)^2 * mean P) := by
      field_simp
    rw [e2] at h'
    exact h'
  · intro b hb
    have htb : 0 < (b - t)^2 := by
      have : 0 < b - t := by linarith
      positivity
    have key : mean P - I ≤ t/(b-t)^2 * secondAbout P b := by
      unfold secondAbout mean
      rw [hIdef, hI, ← integral_sub hx hind, ← integral_const_mul]
      apply integral_mono (hx.sub hind) ((hsq b).const_mul _)
      intro x
      show x - Set.indicator (Set.Ici t) (fun x : ℝ => x) x ≤ t/(b-t)^2 * (x-b)^2
      by_cases hxt : x ∈ Set.Ici t
      · rw [Set.indicator_of_mem hxt, sub_self]
        exact mul_nonneg (div_nonneg ht (sq_nonneg _)) (sq_nonneg _)
      · rw [Set.indicator_of_notMem hxt, sub_zero, div_mul_eq_mul_div, le_div_iff₀ htb]
        have hxt' : x < t := not_le.mp hxt
        have h1 : 0 ≤ b^2 - t*x := by
          by_cases hx0 : 0 ≤ x
          · nlinarith
          · push Not at hx0
            nlinarith [mul_nonneg ht (neg_nonneg.mpr hx0.le), sq_nonneg b]
        nlinarith [mul_nonneg (sub_nonneg.mpr hxt'.le) h1]
    have h' := div_le_div_of_nonneg_right key hm.le
    have e1 : (mean P - I)/mean P = 1 - I/mean P := by
      field_simp
    have e2 : (t/(b-t)^2 * secondAbout P b)/mean P
        = t * secondAbout P b/((b-t)^2 * mean P) := by
      field_simp
    rw [e1, e2] at h'
    linarith
