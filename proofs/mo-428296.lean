import OMAStatements.S_mo_428296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_428296.main := by
  intro a ha hae
  have hcont : Continuous (fun z : ℝ => z * Real.exp z) := by fun_prop
  have hmono : ∀ x y : ℝ, 0 ≤ x → x < y → x * Real.exp x < y * Real.exp y := by
    intro x y hx hxy
    have h1 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
    have h2 : 0 < Real.exp x := Real.exp_pos x
    nlinarith
  obtain ⟨w, hw, hwa⟩ : ∃ w ∈ Set.Ioo (0:ℝ) 1, w * Real.exp w = a := by
    have := intermediate_value_Ioo (f := fun z : ℝ => z * Real.exp z) (a := 0) (b := 1)
      (by norm_num) hcont.continuousOn
    apply this
    simp only [zero_mul, one_mul, Set.mem_Ioo]
    exact ⟨ha, hae⟩
  have hinv : ∀ x : ℝ, Real.exp (-x) * Real.exp x = 1 := by
    intro x; rw [← Real.exp_add]; simp
  refine ⟨w, hw, hwa, ?_, ?_⟩
  · intro z hz
    have hz0 : 0 < z := by
      by_contra h
      rw [not_lt] at h
      have : z * Real.exp z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos z).le
      linarith
    rcases lt_trichotomy z w with h | h | h
    · have := hmono z w hz0.le h; linarith
    · exact h
    · have := hmono w z hw.1.le h; linarith
  · have hsplit : (∫ x in (0:ℝ)..1, max (a * Real.exp (-x) - x) 0)
        = (∫ x in (0:ℝ)..w, max (a * Real.exp (-x) - x) 0)
          + ∫ x in w..1, max (a * Real.exp (-x) - x) 0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals] <;>
        apply Continuous.intervalIntegrable <;> fun_prop
    have h1 : (∫ x in (0:ℝ)..w, max (a * Real.exp (-x) - x) 0)
        = ∫ x in (0:ℝ)..w, (a * Real.exp (-x) - x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hw.1.le] at hx
      apply max_eq_left
      have hxw : x * Real.exp x ≤ a := by
        rcases eq_or_lt_of_le hx.2 with h | h
        · rw [h, hwa]
        · have := hmono x w hx.1 h; linarith
      have hp := Real.exp_pos (-x)
      have : x = (x * Real.exp x) * Real.exp (-x) := by
        rw [mul_assoc, mul_comm (Real.exp x), hinv, mul_one]
      have : (x * Real.exp x) * Real.exp (-x) ≤ a * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hxw hp.le
      linarith
    have h2 : (∫ x in w..1, max (a * Real.exp (-x) - x) 0) = ∫ x in w..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hw.2.le] at hx
      apply max_eq_right
      have hxw : a ≤ x * Real.exp x := by
        rcases eq_or_lt_of_le hx.1 with h | h
        · rw [← h, hwa]
        · have := hmono w x hw.1.le h; linarith
      have hp := Real.exp_pos (-x)
      have e1 : x = (x * Real.exp x) * Real.exp (-x) := by
        rw [mul_assoc, mul_comm (Real.exp x), hinv, mul_one]
      have : a * Real.exp (-x) ≤ (x * Real.exp x) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hxw hp.le
      linarith
    have h3 : (∫ x in (0:ℝ)..w, (a * Real.exp (-x) - x)) = a - w - w ^ 2 / 2 := by
      have hd : ∀ x ∈ Set.uIcc (0:ℝ) w,
          HasDerivAt (fun t : ℝ => -a * Real.exp (-t) - t ^ 2 / 2) (a * Real.exp (-x) - x) x := by
        intro x _
        have h := (((hasDerivAt_neg x).exp).const_mul (-a)).sub (((hasDerivAt_pow 2 x)).div_const 2)
        exact HasDerivAt.congr_deriv (f := fun t : ℝ => -a * Real.exp (-t) - t ^ 2 / 2) h
          (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ => a * Real.exp (-x) - x).intervalIntegrable _ _)]
      have hw' : a * Real.exp (-w) = w := by
        rw [← hwa, mul_assoc, mul_comm (Real.exp w), hinv, mul_one]
      simp only [neg_zero, Real.exp_zero]
      linarith [hw']
    rw [hsplit, h1, h2, h3]
    simp
