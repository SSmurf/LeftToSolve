import OMAStatements.S_arxiv_2404_00479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_00479.main := by
  intro p a b hp ha hb
  have hr : 1 ≤ p - 1 := by linarith
  have hmul : ∀ x : ℝ, 0 ≤ x → x ^ (p - 2) * x = x ^ (p - 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx with h | h
    · rw [← h, mul_zero, Real.zero_rpow (by linarith)]
    · rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub_one h.ne']
      field_simp
  have hmaxa : a ^ (p - 2) ≤ max (a ^ (p - 2)) (b ^ (p - 2)) := le_max_left _ _
  have hmaxb : b ^ (p - 2) ≤ max (a ^ (p - 2)) (b ^ (p - 2)) := le_max_right _ _
  have hp1 : 0 ≤ p - 1 := by linarith
  rcases le_or_gt b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.2 hba), hmul (a - b) (sub_nonneg.2 hba)]
    have key : a ^ (p - 1) - (a - b) ^ (p - 1) ≤ (p - 1) * a ^ (p - 2) * b := by
      rcases eq_or_lt_of_le ha with h | h
      · have hb0 : b = 0 := by linarith
        rw [← h, hb0]
        simp
      · have hs : -1 ≤ -(b / a) := by
          rw [neg_le_neg_iff, div_le_one h]
          exact hba
        have hB := one_add_mul_self_le_rpow_one_add hs hr
        have e1 : 1 + -(b / a) = (a - b) / a := by
          field_simp
          ring
        rw [e1, Real.div_rpow (sub_nonneg.2 hba) h.le] at hB
        have hapos : 0 < a ^ (p - 1) := Real.rpow_pos_of_pos h _
        rw [le_div_iff₀ hapos] at hB
        have e3 : (1 + (p - 1) * -(b / a)) * a ^ (p - 1)
            = a ^ (p - 1) - (p - 1) * a ^ (p - 2) * b := by
          rw [← hmul a ha]
          field_simp
          ring
        linarith
    calc a ^ (p - 1) - (a - b) ^ (p - 1) ≤ (p - 1) * a ^ (p - 2) * b := key
      _ ≤ (p - 1) * max (a ^ (p - 2)) (b ^ (p - 2)) * b := by gcongr
  · have hneg : a - b < 0 := by linarith
    rw [abs_of_neg hneg]
    have e : (-(a - b)) ^ (p - 2) * (a - b) = -((b - a) ^ (p - 1)) := by
      rw [neg_sub, ← hmul (b - a) (by linarith)]
      ring
    rw [e, sub_neg_eq_add]
    have h1 := Real.add_rpow_le_rpow_add ha (by linarith : 0 ≤ b - a) hr
    rw [add_sub_cancel] at h1
    have hb2 : 0 ≤ b ^ (p - 2) := Real.rpow_nonneg hb _
    calc a ^ (p - 1) + (b - a) ^ (p - 1) ≤ b ^ (p - 1) := h1
      _ = b ^ (p - 2) * b := (hmul b hb).symm
      _ ≤ (p - 1) * b ^ (p - 2) * b := by nlinarith [mul_nonneg hb2 hb]
      _ ≤ (p - 1) * max (a ^ (p - 2)) (b ^ (p - 2)) * b := by gcongr
