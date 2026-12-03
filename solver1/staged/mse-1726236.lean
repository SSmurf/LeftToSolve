import OMAStatements.S_mse_1726236

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold OMA.S_mse_1726236.product
    apply Finset.prod_pos
    intro p _
    split_ifs with hp
    · have h1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      have h2 : 0 < 1 - 1 / (p : ℚ) := by
        rw [sub_pos, div_lt_one (by linarith)]; exact h1
      positivity
    · norm_num
  · intro p hp
    have hq : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hsplit : OMA.S_mse_1726236.product p =
        OMA.S_mse_1726236.product (p - 1) * (1 - 1 / (p : ℚ))⁻¹ := by
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
      simp only [Nat.add_sub_cancel]
      unfold OMA.S_mse_1726236.product
      rw [Finset.prod_range_succ, if_pos hp]
    rw [hsplit]
    have hne : (p : ℚ) - 1 ≠ 0 := by linarith
    have hne' : (p : ℚ) ≠ 0 := by linarith
    field_simp
    ring
  · intro n hn hnp
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    unfold OMA.S_mse_1726236.product
    rw [Finset.prod_range_succ, if_neg hnp, mul_one]
