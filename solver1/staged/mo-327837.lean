import OMAStatements.S_mo_327837

open Filter OMA.S_mo_327837

theorem OMA.solution : type_of% @OMA.S_mo_327837.main := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have bounds : ∀ n : ℕ, (n : ℝ) - Real.logb 2 (n + 1) ≤ f n ∧ f n ≤ n := by
    intro n
    have hS : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hcpos : ∀ k ∈ Finset.range (n + 1), (0 : ℝ) < n.choose k := by
      intro k hk
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hf : f n = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Real.log (n.choose k)) /
        (Real.log 2 * 2 ^ n) := by
      rw [f, ← div_div]
      congr 1
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [Real.logb, mul_div_assoc]
    constructor
    · have hn1 : (0 : ℝ) < n + 1 := by positivity
      have key : ∀ k ∈ Finset.range (n + 1), (n.choose k : ℝ) - 2 ^ n / (n + 1) ≤
          (n.choose k : ℝ) * (Real.log (n.choose k) + Real.log (n + 1) - n * Real.log 2) := by
        intro k hk
        have hc := hcpos k hk
        have hx : 0 < (n.choose k : ℝ) * (n + 1) / 2 ^ n := by positivity
        have h1 := Real.one_sub_inv_le_log_of_pos hx
        have h2 : Real.log ((n.choose k : ℝ) * (n + 1) / 2 ^ n) =
            Real.log (n.choose k) + Real.log (n + 1) - n * Real.log 2 := by
          rw [Real.log_div (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
        rw [h2] at h1
        have h3 : (n.choose k : ℝ) * (1 - ((n.choose k : ℝ) * (n + 1) / 2 ^ n)⁻¹) =
            (n.choose k : ℝ) - 2 ^ n / (n + 1) := by
          field_simp
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h1 hc.le
      have hsum := Finset.sum_le_sum key
      rw [Finset.sum_sub_distrib, hS, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hsum2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (Real.log (n.choose k) + Real.log (n + 1) - n * Real.log 2) =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Real.log (n.choose k) +
            (Real.log (n + 1) - n * Real.log 2) * 2 ^ n := by
        rw [← hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      have hsimp : ((n + 1 : ℕ) : ℝ) * (2 ^ n / (n + 1)) = 2 ^ n := by
        push_cast
        field_simp
      rw [hsum2, hsimp, sub_self] at hsum
      rw [hf, Real.logb, le_div_iff₀ (by positivity)]
      have e : ((n : ℝ) - Real.log (n + 1) / Real.log 2) * (Real.log 2 * 2 ^ n) =
          (n * Real.log 2 - Real.log (n + 1)) * 2 ^ n := by
        field_simp
      rw [e]
      linarith
    · rw [hf, div_le_iff₀ (by positivity)]
      have hle : ∀ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Real.log (n.choose k) ≤
          (n.choose k : ℝ) * (n * Real.log 2) := by
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (hcpos k hk).le
        rw [← Real.log_pow]
        apply Real.log_le_log (hcpos k hk)
        exact_mod_cast Nat.choose_le_two_pow n k
      calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Real.log (n.choose k)
          ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (n * Real.log 2) :=
            Finset.sum_le_sum hle
        _ = n * (Real.log 2 * 2 ^ n) := by
            rw [← Finset.sum_mul, hS]
            ring
  refine ⟨bounds, ?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.logb 2 ((n : ℝ) + 1) / n) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h3 := (h1.comp h2).div_const (Real.log 2)
    rw [zero_div] at h3
    refine h3.congr (fun n => ?_)
    simp only [Function.comp_apply, pow_one, one_mul, add_neg_cancel_right, Real.logb]
    ring
  have hlow : Tendsto (fun n : ℕ => 1 - Real.logb 2 ((n : ℝ) + 1) / n) atTop (nhds 1) := by
    have := hlim.const_sub 1
    rwa [sub_zero] at this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
    have e : 1 - Real.logb 2 ((n : ℝ) + 1) / n = ((n : ℝ) - Real.logb 2 (n + 1)) / n := by
      field_simp
    rw [e]
    exact (div_le_div_iff_of_pos_right hn').mpr (bounds n).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_one_of_le₀ (bounds n).2 hn'.le
