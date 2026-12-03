import OMAStatements.S_mo_69833
import Mathlib

namespace OMA.S_mo_69833.Proof

theorem key (y : ℝ) : Real.sin y ^ 2 * (1 + y ^ 2 / 32) ≤ y ^ 2 := by
  by_cases hy : |y| ≤ 2
  · have ht : |y / 2| ≤ 1 := by
      rw [abs_div, abs_two]
      linarith
    have hb := Real.sin_bound ht
    have hy2 : y = 2 * (y / 2) := by ring
    generalize y / 2 = t at ht hb hy2
    have ht2 : t ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg t]
    have h1 : |Real.sin t| ≤ |t| * (1 - t ^ 2 / 8) := by
      have h2 : |Real.sin t| ≤ |t - t ^ 3 / 6| + |t| ^ 5 / 100 := by
        have := abs_sub_abs_le_abs_sub (Real.sin t) (t - t ^ 3 / 6)
        linarith
      have h3 : |t - t ^ 3 / 6| = |t| * (1 - t ^ 2 / 6) := by
        have h : t - t ^ 3 / 6 = t * (1 - t ^ 2 / 6) := by ring
        rw [h, abs_mul, abs_of_nonneg (a := 1 - t ^ 2 / 6) (by linarith)]
      have h4 : |t| ^ 5 ≤ |t| * t ^ 2 := by
        have h : |t| ^ 5 = |t| * t ^ 2 * t ^ 2 := by
          rw [← sq_abs t]
          ring
        rw [h]
        have h0 : 0 ≤ |t| * t ^ 2 := mul_nonneg (abs_nonneg t) (sq_nonneg t)
        nlinarith
      rw [h3] at h2
      nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg t) (sq_nonneg t)]
    have h5 : Real.sin t ^ 2 ≤ t ^ 2 * (1 - t ^ 2 / 8) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, sq_abs] at this
      exact this
    have h6 : Real.sin y ^ 2 ≤ 4 * Real.sin t ^ 2 := by
      rw [hy2, Real.sin_two_mul]
      have hc : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
      nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (Real.sin t))]
    have hu0 : 0 ≤ t ^ 2 / 8 := by positivity
    have hu1 : t ^ 2 / 8 ≤ 1 / 8 := by linarith
    have h7 : (1 - t ^ 2 / 8) ^ 2 * (1 + t ^ 2 / 8) ≤ 1 := by
      generalize t ^ 2 / 8 = u at hu0 hu1
      nlinarith [mul_nonneg hu0 hu0]
    have h8 : y ^ 2 / 32 = t ^ 2 / 8 := by
      rw [hy2]
      ring
    rw [h8]
    have h9 : 0 ≤ 1 + t ^ 2 / 8 := by linarith
    calc Real.sin y ^ 2 * (1 + t ^ 2 / 8)
        ≤ 4 * (t ^ 2 * (1 - t ^ 2 / 8) ^ 2) * (1 + t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right (by linarith) h9
      _ = 4 * t ^ 2 * ((1 - t ^ 2 / 8) ^ 2 * (1 + t ^ 2 / 8)) := by ring
      _ ≤ 4 * t ^ 2 * 1 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = y ^ 2 := by rw [hy2]; ring
  · rw [not_le] at hy
    have h4 : 4 < y ^ 2 := by
      rw [← sq_abs]
      nlinarith
    nlinarith [Real.sin_sq_le_one y, sq_nonneg (Real.sin y)]

theorem sinc_bound (y : ℝ) : Real.sinc y ^ 2 * (1 + y ^ 2 / 32) ≤ 1 := by
  by_cases hy : y = 0
  · subst hy
    simp
  · rw [Real.sinc_of_ne_zero hy, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact key y

theorem one_add_sum_le {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i, a i ≤ ∏ i, (1 + a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun i => a i.succ) (fun i => ha i.succ)
    have h2 : 0 ≤ ∑ i : Fin n, a i.succ := Finset.sum_nonneg fun i _ => ha i.succ
    nlinarith [ha 0, mul_nonneg (ha 0) h2]

end OMA.S_mo_69833.Proof

open OMA.S_mo_69833 OMA.S_mo_69833.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_69833.main := by
  refine ⟨1 + 32 / Real.pi ^ 2, fun n ξ => ?_⟩
  have hpi : 0 < Real.pi ^ 2 / 32 := by positivity
  set c := Real.pi ^ 2 / 32 with hc
  set S := ∑ i, ξ i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hterm : ∀ i, Real.sinc (Real.pi * ξ i) ^ 2 ≤ (1 + c * ξ i ^ 2)⁻¹ := by
    intro i
    have h := sinc_bound (Real.pi * ξ i)
    have hpos : 0 < 1 + c * ξ i ^ 2 := by positivity
    rw [← one_div, le_div_iff₀ hpos]
    have e : 1 + (Real.pi * ξ i) ^ 2 / 32 = 1 + c * ξ i ^ 2 := by
      rw [hc]
      ring
    rwa [e] at h
  have hprod : ∏ i, Real.sinc (Real.pi * ξ i) ^ 2 ≤ (1 + c * S)⁻¹ := by
    calc ∏ i, Real.sinc (Real.pi * ξ i) ^ 2 ≤ ∏ i, (1 + c * ξ i ^ 2)⁻¹ :=
          Finset.prod_le_prod (fun i _ => sq_nonneg _) (fun i _ => hterm i)
      _ = (∏ i, (1 + c * ξ i ^ 2))⁻¹ := Finset.prod_inv_distrib _
      _ ≤ (1 + c * S)⁻¹ := by
          apply inv_anti₀ (by positivity)
          have := one_add_sum_le (fun i => c * ξ i ^ 2) (fun i => by positivity)
          rwa [← Finset.mul_sum] at this
  have hm2 : m n ξ ^ 2 = S * ∏ i, Real.sinc (Real.pi * ξ i) ^ 2 := by
    unfold m
    rw [mul_pow, Real.sq_sqrt hS0, Finset.prod_pow]
  have hm3 : m n ξ ^ 2 ≤ 32 / Real.pi ^ 2 := by
    rw [hm2]
    have h1 : S * ∏ i, Real.sinc (Real.pi * ξ i) ^ 2 ≤ S * (1 + c * S)⁻¹ :=
      mul_le_mul_of_nonneg_left hprod hS0
    have h2 : S * (1 + c * S)⁻¹ ≤ 32 / Real.pi ^ 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [hc]
      nlinarith [mul_nonneg hpi.le hS0]
    linarith
  nlinarith [sq_nonneg (|m n ξ| - 1), sq_abs (m n ξ)]
