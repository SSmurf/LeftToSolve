import OMAStatements.S_arxiv_1806_04220
import Mathlib

namespace OMA.S_arxiv_1806_04220.Proof

open OMA.S_arxiv_1806_04220

theorem overlap_eq {d n : ℕ} (q p : LatticePath d n) :
    (overlap q p : ℝ) = ∑ k : Fin n, if pos q k = pos p k then (1 : ℝ) else 0 := by
  unfold overlap
  rw [Finset.card_filter]
  push_cast
  rfl

theorem sq_le {d n : ℕ} (μ : LatticePath d n → ℝ) (hμ : ∀ p, 0 ≤ μ p) (hn : 0 < n)
    (p : LatticePath d n) : ellAt μ p ^ 2 ≤ rho μ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a : Fin n → ℝ := fun k => ∑ q, μ q * (if pos q k = pos p k then (1 : ℝ) else 0) with ha
  have h1 : ∑ q, μ q * (overlap q p : ℝ) = ∑ k, a k := by
    simp only [overlap_eq, ha, Finset.mul_sum]
    exact Finset.sum_comm
  have h2 : (∑ k, a k) ^ 2 ≤ n * ∑ k, a k ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := a)
    simpa using this
  have h3 : ∀ k, a k ^ 2 ≤
      ∑ q, ∑ q', μ q * μ q' * (if pos q k = pos q' k then (1 : ℝ) else 0) := by
    intro k
    rw [sq, ha]
    simp only
    rw [Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ => ?_
    have := mul_nonneg (hμ q) (hμ q')
    have hi : (0 : ℝ) ≤ (if pos q k = pos q' k then (1 : ℝ) else 0) := by
      split_ifs
      · exact zero_le_one
      · exact le_refl _
    by_cases h1 : pos q k = pos p k
    · by_cases h2 : pos q' k = pos p k
      · rw [if_pos h1, if_pos h2, if_pos (h1.trans h2.symm)]
        exact le_of_eq (by ring)
      · rw [if_neg h2, mul_zero, mul_zero]
        exact mul_nonneg this hi
    · rw [if_neg h1, mul_zero, zero_mul]
      exact mul_nonneg this hi
  have h4 : ∑ k : Fin n, ∑ q, ∑ q', μ q * μ q' * (if pos q k = pos q' k then (1 : ℝ) else 0)
      = ∑ q, ∑ q', μ q * μ q' * (overlap q q' : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [overlap_eq, Finset.mul_sum]
  have h5 : ∑ k, a k ^ 2 ≤ ∑ q, ∑ q', μ q * μ q' * (overlap q q' : ℝ) := by
    rw [← h4]
    exact Finset.sum_le_sum fun k _ => h3 k
  unfold ellAt rho
  rw [h1, div_pow, div_le_div_iff₀ (by positivity) hn']
  calc (∑ k, a k) ^ 2 * n ≤ (n * ∑ k, a k ^ 2) * n := by
        exact mul_le_mul_of_nonneg_right h2 hn'.le
    _ ≤ (n * ∑ q, ∑ q', μ q * μ q' * (overlap q q' : ℝ)) * n := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hn'.le) hn'.le
    _ = (∑ q, ∑ q', μ q * μ q' * (overlap q q' : ℝ)) * (n : ℝ) ^ 2 := by ring

end OMA.S_arxiv_1806_04220.Proof

open OMA.S_arxiv_1806_04220 OMA.S_arxiv_1806_04220.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_04220.main := by
  intro d n μ hμ hsum
  have hne : Nonempty (LatticePath d n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨p0, hp0⟩ := exists_eq_ciSup_of_finite (f := fun p => ellAt μ p)
  have hell : ell μ = ellAt μ p0 := hp0.symm
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ellAt μ p0 = 0 := by simp [ellAt]
    have h1 : rho μ = 0 := by simp [rho]
    rw [hell, h0, h1]
    norm_num
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨by rw [hell]; exact sq_le μ hμ hn p0, ?_⟩
    have hle : ∀ p, ellAt μ p ≤ ell μ := fun p =>
      le_ciSup (Finite.bddAbove_range fun p => ellAt μ p) p
    have hrho : rho μ = ∑ q', μ q' * ellAt μ q' := by
      unfold rho ellAt
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hrho]
    calc ∑ q', μ q' * ellAt μ q' ≤ ∑ q', μ q' * ell μ :=
          Finset.sum_le_sum fun q' _ => mul_le_mul_of_nonneg_left (hle q') (hμ q')
      _ = ell μ := by rw [← Finset.sum_mul, hsum, one_mul]
