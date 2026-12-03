import OMAStatements.S_arxiv_1901_05276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_05276.main := by
  intro lam z hlam hz
  have hnz : (2 : ℝ) ≤ ‖z‖ := le_trans hz (Complex.re_le_norm z)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnz
    norm_num at hnz
  set w : ℂ := Complex.exp (-z) / z with hw
  have he2 : Real.exp (-z.re) ≤ 0.14 := by
    have h1 : Real.exp (-z.re) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, Real.exp_neg]
      norm_num
    have h3 : (2.7 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h4 : (7.29 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
    have h5 : (Real.exp 1 ^ 2)⁻¹ ≤ 0.14 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      have : (0.14 : ℝ)⁻¹ ≤ 7.29 := by norm_num
      linarith
    linarith
  have hwn : ‖w‖ = Real.exp (-z.re) / ‖z‖ := by
    rw [hw, norm_div, Complex.norm_exp]
    simp
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwn, div_le_one (by linarith)]
    linarith
  have h1 := Complex.norm_exp_sub_one_le hw1
  have h2 : ‖z * (Complex.exp w - 1)‖ ≤ 2 * Real.exp (-z.re) := by
    rw [norm_mul]
    calc ‖z‖ * ‖Complex.exp w - 1‖ ≤ ‖z‖ * (2 * ‖w‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = 2 * Real.exp (-z.re) := by
          rw [hwn]
          field_simp
  have h3 : -(2 * Real.exp (-z.re)) ≤ (z * (Complex.exp w - 1)).re := by
    have := Complex.abs_re_le_norm (z * (Complex.exp w - 1))
    have := neg_abs_le (z * (Complex.exp w - 1)).re
    linarith
  have h4 : (z * Complex.exp w).re = z.re + (z * (Complex.exp w - 1)).re := by
    rw [← Complex.add_re]
    congr 1
    ring
  have h5 : 0.7 * z.re ≤ (z * Complex.exp w).re := by
    rw [h4]
    linarith
  have h6 : (OMA.S_arxiv_1901_05276.f lam z).re = lam * (z * Complex.exp w).re := by
    unfold OMA.S_arxiv_1901_05276.f
    rw [mul_assoc, Complex.re_ofReal_mul]
  rw [h6]
  have := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ lam by linarith)
  linarith
