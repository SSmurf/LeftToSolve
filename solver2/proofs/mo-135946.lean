import OMAStatements.S_mo_135946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135946.main := by
  intro f g hf hg
  by_cases h0 : g 0 = 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  by_cases h1 : g 1 = 1
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hF : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x => f x - x ^ 2 / 2) (g x - x) (Set.Icc 0 1) x := by
    intro x hx
    have h2 : HasDerivWithinAt (fun x : ℝ => x ^ 2 / 2) x (Set.Icc 0 1) x := by
      have h3 := ((hasDerivAt_pow 2 x).div_const 2).hasDerivWithinAt (s := Set.Icc 0 1)
      exact h3.congr_deriv (by norm_num)
    exact (hf x hx).sub h2
  have ha : (0 : ℝ) < g 0 - 0 := by
    have h2 := (hg 0 ⟨le_rfl, zero_le_one⟩).1
    rw [sub_zero]
    exact lt_of_le_of_ne h2 (Ne.symm h0)
  have hb : g 1 - 1 < 0 := by
    have h2 := (hg 1 ⟨zero_le_one, le_rfl⟩).2
    exact sub_neg.mpr (lt_of_le_of_ne h2 h1)
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt zero_le_one hF ha hb
  exact ⟨c, ⟨hc.1.le, hc.2.le⟩, sub_eq_zero.mp hc0⟩
