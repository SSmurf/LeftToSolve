import OMAStatements.S_arxiv_2512_12418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_12418.main := by
  constructor
  · simp [OMA.S_arxiv_2512_12418.A, Matrix.det_fin_three]
  · intro x
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp [OMA.S_arxiv_2512_12418.A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
      have hx1 : x 1 * (x 1 ^ 3 - x 1 - 1) = 0 := by
        rw [← h1] at h2; linear_combination h2
      rcases mul_eq_zero.mp hx1 with h10 | h13
      · have h20 : x 2 = 0 := by rw [← h1, h10]; ring
        have h00 : x 0 * (x 0 - 1) = 0 := by rw [h10, h20] at h0; linear_combination h0
        rcases mul_eq_zero.mp h00 with a | a
        · left; ext i; fin_cases i <;> simp [a, h10, h20]
        · right; ext i; fin_cases i <;> simp [sub_eq_zero.mp a, h10, h20]
      · exfalso
        have hq : 3 * x 1 ^ 2 + 2 * x 1 ≤ 1 / 4 := by
          rw [← h1] at h0; nlinarith [sq_nonneg (x 0 - 1 / 2)]
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 1 + 1), sq_nonneg (x 1 - 1 / 2), sq_nonneg (x 1 + 1 / 3)]
    · rintro (rfl | rfl) i <;> fin_cases i <;>
        simp [OMA.S_arxiv_2512_12418.A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
