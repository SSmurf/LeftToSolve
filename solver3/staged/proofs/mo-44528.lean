import OMAStatements.S_mo_44528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44528.main := by
  intro H hH1 hH2 h
  have hp1 : 0 < 2 * H - 1 := by linarith
  set ε : ℝ := (1 / 4 : ℝ) ^ (1 / (2 * H - 1)) with hε
  have hε0 : 0 < ε := by positivity
  have h6 : ε ^ (2 * H) = ε / 4 := by
    have e1 : ε ^ (2 * H - 1) = 1 / 4 := by
      rw [hε, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hp1.ne', Real.rpow_one]
    have e2 : ε ^ (2 * H) = ε ^ (1 + (2 * H - 1)) := by ring_nf
    rw [e2, Real.rpow_add hε0, Real.rpow_one, e1]
    ring
  have hy : 1 + 2 * H * ε ≤ (1 + ε) ^ (2 * H) :=
    one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
  set y : ℝ := (1 + ε) ^ (2 * H) with hydef
  have h1 : max (1:ℝ) (1 + ε) = 1 + ε := max_eq_right (by linarith)
  have h2 : max (1 + ε) (1:ℝ) = 1 + ε := max_eq_left (by linarith)
  have h3 : |1 + ε - 1| = ε := by rw [add_sub_cancel_left, abs_of_pos hε0]
  have h4 : |1 - (1 + ε)| = ε := by
    rw [abs_sub_comm, add_sub_cancel_left, abs_of_pos hε0]
  have h5 : (0:ℝ) ^ (2 * H) = 0 := Real.zero_rpow (by linarith)
  have key := h 2 ![1, 1 + ε] ![-(y - ε / 4), 1] (by
    intro i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, max_self,
    sub_self, abs_zero, h1, h2, h3, h4, h5, h6, Real.one_rpow, ← hydef] at key
  have hyε : 1 + ε ≤ y := by nlinarith
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ y) (by linarith : (0:ℝ) ≤ y - 1 - ε / 2),
    sq_nonneg ε, hε0]
