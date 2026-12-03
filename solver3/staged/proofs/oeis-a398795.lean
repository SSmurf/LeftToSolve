import OMAStatements.S_oeis_a398795
import Mathlib

open OMA.S_oeis_a398795 in
theorem OMA.solution : type_of% @OMA.S_oeis_a398795.main := by
  refine ⟨?_, 4, by norm_num, by decide +kernel, by decide +kernel⟩
  intro q x y hxy
  have h1 : meanChange q x y = ((1 + (q : ℚ))/4) * (y-x) := by
    simp [meanChange, branch]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  constructor
  · intro h
    have h2 : ((1 + (q:ℚ))/4 - 1) * (y - x) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : (q : ℚ) = 3 := by linarith
      exact_mod_cast this
    · exact absurd h3 hne
  · rintro rfl
    norm_num
