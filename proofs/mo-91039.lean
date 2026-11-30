import OMAStatements.S_mo_91039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_91039.main := by
  intro n t htn
  rw [Real.rpow_def_of_pos two_pos]
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hexp : Real.log 2 * ((n:ℝ) * (Real.binEntropy ((t:ℝ)/n) / Real.log 2))
      = n * Real.binEntropy ((t:ℝ)/n) := by field_simp
  rw [hexp]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hn : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (t:ℝ)/n := ⟨_, rfl⟩
  rw [← hp]
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp2 : p ≤ 1/2 := by
    rw [hp, div_le_iff₀ hnR]
    have : (2*t:ℝ) ≤ n := by exact_mod_cast htn
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - p := ⟨_, rfl⟩
  have hq0 : 0 < q := by linarith
  have hpq : p ≤ q := by linarith
  have hnp : (n:ℝ) * p = t := by rw [hp]; field_simp
  have hH : (n:ℝ) * Real.binEntropy p
      = -((t:ℕ) * Real.log p + ((n - t : ℕ) : ℕ) * Real.log q) := by
    rw [Real.binEntropy, Nat.cast_sub (by omega), Real.log_inv, Real.log_inv, ← hq]
    have h2 : (n:ℝ) * q = n - t := by rw [hq]; linarith
    linear_combination (-Real.log p) * hnp - Real.log q * h2
  have hE : Real.exp ((n:ℝ) * Real.binEntropy p) * (p^t * q^(n-t)) = 1 := by
    rw [hH, Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hp0, Real.exp_log hq0]
    have : p ^ t * q ^ (n - t) ≠ 0 := (mul_pos (pow_pos hp0 _) (pow_pos hq0 _)).ne'
    exact inv_mul_cancel₀ this
  have hmain : (∑ i ∈ Finset.range (t+1), (n.choose i : ℝ)) * (p^t * q^(n-t)) ≤ 1 := by
    have h1 : (1:ℝ) = ∑ i ∈ Finset.range (n+1), p^i * q^(n-i) * (n.choose i) := by
      rw [← add_pow, hq]; simp
    rw [h1, Finset.sum_mul]
    calc _ ≤ ∑ i ∈ Finset.range (t+1), p^i * q^(n-i) * (n.choose i) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          have e1 : p^t = p^i * p^(t-i) := by rw [← pow_add]; congr 1; omega
          have e2 : q^(n-i) = q^(t-i) * q^(n-t) := by rw [← pow_add]; congr 1; omega
          have e3 : p^(t-i) ≤ q^(t-i) := pow_le_pow_left₀ hp0.le hpq _
          rw [e1, e2]
          have h4 : p ^ i * p ^ (t - i) * q ^ (n - t) ≤ p ^ i * (q ^ (t - i) * q ^ (n - t)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right e3 (pow_nonneg hq0.le _)) (pow_nonneg hp0.le _)
          calc (n.choose i:ℝ) * (p ^ i * p ^ (t - i) * q ^ (n - t))
              ≤ (n.choose i:ℝ) * (p ^ i * (q ^ (t - i) * q ^ (n - t))) :=
                mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
            _ = _ := by ring
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            rw [Finset.mem_range] at hi ⊢
            omega
          · intro i _ _
            exact mul_nonneg (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq0.le _))
              (Nat.cast_nonneg _)
  have hpos : 0 < p^t * q^(n-t) := mul_pos (pow_pos hp0 _) (pow_pos hq0 _)
  have : (∑ i ∈ Finset.range (t+1), (n.choose i : ℝ)) * (p^t * q^(n-t))
      ≤ Real.exp ((n:ℝ) * Real.binEntropy p) * (p^t * q^(n-t)) := by rw [hE]; exact hmain
  exact le_of_mul_le_mul_right this hpos
