import OMAStatements.S_mo_281008
import Mathlib

open OMA.S_mo_281008 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  rintro ⟨c, hc, H⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (8 / c^2 + 4)
  have h8pos : 0 < 8 / c^2 := by positivity
  have hk4 : (4:ℝ) ≤ k := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (1:ℝ) ≤ k)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  push_cast at hk hk4
  have hm3 : (3:ℝ) ≤ m := by linarith
  have hmpos : (0:ℝ) < m := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x : Fin (m+1) → ℝ, x = fun i => if i = 0 then 1 else 0 := ⟨_, rfl⟩
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i
    rw [hxdef]
    by_cases hi : i = 0 <;> simp [hi]
  have hsum : ∑ i, x i = 1 := by rw [hxdef]; simp
  have hx0 : x 0 = 1 := by rw [hxdef]; simp
  have hmean : sampleMean (m+1) 1 x = 1 / ((m:ℝ) + 1) := by
    unfold sampleMean
    rw [hsum]
    push_cast
    ring
  have h := H (m+1) 1 x one_pos (by omega) hx (m : ℝ) hmpos
  have hmem : ({0} : Finset (Fin (m+1))) ∈
      ((Finset.univ : Finset (Fin (m+1))).powersetCard 1).filter
        (fun S => (1 + (m:ℝ)) * sampleMean (m+1) 1 x ≤ S.sum x) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, Finset.card_singleton _⟩, ?_⟩
    rw [hmean, Finset.sum_singleton, hx0, mul_one_div, div_le_one (by positivity)]
    linarith
  have hcard : (1:ℝ) ≤ ((((Finset.univ : Finset (Fin (m+1))).powersetCard 1).filter
        (fun S => (1 + (m:ℝ)) * sampleMean (m+1) 1 x ≤ S.sum x)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  have htail : 1 / ((m:ℝ) + 1) ≤ sampleTail (m+1) 1 x m := by
    unfold sampleTail
    rw [Nat.choose_one_right]
    push_cast
    exact div_le_div_of_nonneg_right hcard (by positivity)
  have hc8 : 8 ≤ c^2 * ((m:ℝ) + 1) := by
    have h1 : 8 / c^2 ≤ (m:ℝ) + 1 := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hy : (m:ℝ) + 1 < Real.exp (c * ((m:ℝ) + 1) / 2) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c * ((m:ℝ) + 1) / 2 by positivity)
    have h2 : (m:ℝ) + 1 ≤ (c * ((m:ℝ) + 1) / 2)^2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hc8 (by positivity : (0:ℝ) ≤ (m:ℝ) + 1)]
    have h3 : 0 < c * ((m:ℝ) + 1) / 2 := by positivity
    linarith
  have hexp : Real.exp (-c * (m:ℝ)^2 * sampleMean (m+1) 1 x)
      ≤ Real.exp (-(c * ((m:ℝ) + 1) / 2)) := by
    apply Real.exp_le_exp.mpr
    rw [hmean, neg_mul, neg_mul, neg_le_neg_iff, mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc.le (by nlinarith : (0:ℝ) ≤ (m:ℝ)^2 - 2 * m - 1)]
  have hfin : Real.exp (-(c * ((m:ℝ) + 1) / 2)) < 1 / ((m:ℝ) + 1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hy
  linarith
