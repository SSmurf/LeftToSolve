import OMAStatements.S_mo_102644
import Mathlib

open OMA.S_mo_102644 in
theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨fun x => by simp [reflectZero], fun x => by simp [reflectOne], fun x => by
    simp only [reflectZero, reflectOne]; ring, fun x => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊(x + 1) / 2⌋ := ⟨_, rfl⟩
  have h1 : (k : ℝ) ≤ (x + 1) / 2 := by rw [hk]; exact Int.floor_le _
  have h2 : (x + 1) / 2 < (k : ℝ) + 1 := by rw [hk]; exact Int.lt_floor_add_one _
  refine ⟨|x - 2 * k|, ⟨⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith⟩, k, ?_⟩, ?_⟩
  · rcases le_total 0 (x - 2 * k) with h | h
    · left; rw [abs_of_nonneg h]; ring
    · right; rw [abs_of_nonpos h]; ring
  · rintro y ⟨⟨hy0, hy1⟩, j, hj⟩
    have key : ∀ (u : ℝ) (m : ℤ), u = 2 * (m : ℝ) → -2 < u → u < 2 → m = 0 := by
      intro u m hu hl hr
      have a1 : ((m : ℤ) : ℝ) < 1 := by linarith
      have a2 : (-1 : ℝ) < ((m : ℤ) : ℝ) := by linarith
      have b1 : m < 1 := by exact_mod_cast a1
      have b2 : -1 < m := by exact_mod_cast a2
      omega
    have hr0 : -1 ≤ x - 2 * k := by linarith
    have hr1 : x - 2 * k < 1 := by linarith
    rcases hj with hj | hj
    · -- x = y + 2 j
      by_cases hy : y = 1
      · -- y = 1 : x - 2k = 1 + 2 (j - k)
        have : j - k + 1 = 0 := key (x - 2 * k + 1) (j - k + 1) (by push_cast; rw [hj, hy]; ring)
          (by linarith) (by linarith)
        have hjk : (j : ℝ) = k - 1 := by
          have : ((j - k + 1 : ℤ) : ℝ) = 0 := by exact_mod_cast this
          push_cast at this; linarith
        rw [hj, hy, hjk]
        have : (1 : ℝ) + 2 * (k - 1) - 2 * k = -1 := by ring
        rw [this]; norm_num
      · have hy1' : y < 1 := lt_of_le_of_ne hy1 hy
        have : j - k = 0 := key (x - 2 * k - y) (j - k) (by push_cast; rw [hj]; ring)
          (by linarith) (by linarith)
        have hjk : (j : ℝ) = k := by
          have : ((j - k : ℤ) : ℝ) = 0 := by exact_mod_cast this
          push_cast at this; linarith
        rw [hj, hjk]
        have : y + 2 * (k : ℝ) - 2 * k = y := by ring
        rw [this, abs_of_nonneg hy0]
    · -- x = -y + 2 j
      have : j - k = 0 := key (x - 2 * k + y) (j - k) (by push_cast; rw [hj]; ring)
        (by linarith) (by linarith)
      have hjk : (j : ℝ) = k := by
        have : ((j - k : ℤ) : ℝ) = 0 := by exact_mod_cast this
        push_cast at this; linarith
      rw [hj, hjk]
      have : -y + 2 * (k : ℝ) - 2 * k = -y := by ring
      rw [this, abs_neg, abs_of_nonneg hy0]
