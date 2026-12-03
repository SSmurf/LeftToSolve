import OMAStatements.S_mo_286515

open OMA.S_mo_286515 in
theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  constructor
  · have hc : ContinuousOn (F k) (Set.Icc 1 2) := by
      unfold F; fun_prop
    have h1 : F k 1 < 0 := by simp only [F, one_pow]; norm_num
    have h2 : 0 < F k 2 := by
      simp only [F]
      have : (2 : ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
      linarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc ⟨h1, h2⟩
    exact ⟨x, hx.1, hx.2, hx0⟩
  · have hc : ContinuousOn (G k) (Set.Icc 1 2) := by
      unfold G; fun_prop
    have h1 : G k 1 < 0 := by simp only [G, one_pow]; norm_num
    have h2 : 0 < G k 2 := by
      simp only [G]
      have e1 : (2 : ℝ) ^ (k + 4) = 2 * 2 ^ (k + 3) := by ring
      have e2 : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
      linarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc ⟨h1, h2⟩
    exact ⟨x, hx.1, hx.2, hx0⟩
