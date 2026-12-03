import OMAStatements.S_mo_293064

namespace P293064

theorem part1 (m : ℕ) :
    ⌊((2 : ℝ) ^ (m + 1) + 1) * Real.logb 2 ((2 : ℝ) ^ (m + 1) + 1) / 2⌋ ≥
      ⌊((2 : ℝ) ^ (m + 1) + 1) * (((m + 2 : ℕ) : ℝ) - 1) / 2⌋ := by
  apply Int.floor_mono
  have hlog : (((m + 2 : ℕ) : ℝ) - 1) ≤ Real.logb 2 ((2 : ℝ) ^ (m + 1) + 1) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (m + 1)) = ((m + 2 : ℕ) : ℝ) - 1 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast
      ring
    rw [← h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) + 1 := by positivity
  have := mul_le_mul_of_nonneg_left hlog hpos
  linarith

theorem part2 (m t : ℕ) (ht : m = t + t) :
    ⌊((2 : ℝ) ^ (m + 1) + 1) * (((m + 2 : ℕ) : ℝ) - 1) / 2⌋ =
      (((2 : ℤ) ^ (m + 1) + 1) * (((m + 2 : ℕ) : ℤ) - 1) - 1) / 2 := by
  have e : ((2 : ℝ) ^ (m + 1) + 1) * (((m + 2 : ℕ) : ℝ) - 1) / 2 =
      ((((2 : ℤ) ^ (m + 1) + 1) * (((m + 2 : ℕ) : ℤ) - 1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e, Int.floor_div_natCast, Int.floor_intCast]
  have hodd : (((2 : ℤ) ^ (m + 1) + 1) * (((m + 2 : ℕ) : ℤ) - 1)) =
      2 * (2 * 2 ^ m * t + 2 ^ m + t) + 1 := by
    rw [ht, pow_succ]
    push_cast
    ring
  rw [hodd]
  push_cast
  omega

theorem part3 (m : ℕ) :
    (((2 : ℤ) ^ (m + 1) + 1) * (((m + 2 : ℕ) : ℤ) - 1) - 1) / 2 =
      (((m + 2 : ℕ) : ℤ) - 1) * 2 ^ m + (((m + 2 : ℕ) : ℤ) - 2) / 2 := by
  have e : ((2 : ℤ) ^ (m + 1) + 1) * (((m + 2 : ℕ) : ℤ) - 1) - 1 =
      2 * ((((m + 2 : ℕ) : ℤ) - 1) * 2 ^ m) + (((m + 2 : ℕ) : ℤ) - 2) := by
    rw [pow_succ]
    push_cast
    ring
  rw [e]
  omega

end P293064

/-- With `k = m + 2`, `m` even: `log₂ (2 ^ (k - 1) + 1) ≥ k - 1`, the product
`(2 ^ (k - 1) + 1) (k - 1)` is odd, and halving it is exact up to the last bit. -/
theorem OMA.solution : type_of% @OMA.S_mo_293064.main := by
  intro k hk hev
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2]
  obtain ⟨t, ht⟩ : Even m := by
    have h2 : Even (m + 2) := hev
    rw [Nat.even_add] at h2
    exact h2.2 (by decide)
  exact ⟨P293064.part1 m, P293064.part2 m t ht, P293064.part3 m⟩
