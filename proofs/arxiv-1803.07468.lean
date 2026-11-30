import OMAStatements.S_arxiv_1803_07468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_07468.main := by
  constructor
  · rintro D N K L S hD hDN ⟨hL, hS, hK, h1, h2⟩
    subst h2
    have hL2 : L ^ 2 = 1 := by rcases hL with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ?_⟩
    · have h3 : K * (S ^ 2 * ((S + L) * (S * (K - 1) + L) - D)
          - D * ((S + L) * (S * (K - 1) + L) - 1)) = 0 := by
        linear_combination (-(S ^ 2 + (S + L) * (S * (K - 1) + L) - 1)) * h1
          + S * (S * (K - 1) + L) * (-1) * hL2
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hK
      · linarith
    · by_contra hlt
      have hS1 : S = 1 := by omega
      subst hS1
      rcases hL with rfl | rfl
      · have h4 : K * (D - 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.mp h4 with h | h
        · exact hK h
        · omega
      · simp at hDN
        omega
    · linear_combination (S + L) * h1
  · rintro D N K L S hD hDN hL hS h1 h2
    have hL2 : L ^ 2 = 1 := by rcases hL with rfl | rfl <;> norm_num
    have hS0 : S ≠ 0 := by
      rintro rfl
      have h3 : D * (N - 1) = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp h3 with h | h <;> omega
    have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    have hN0 : N ≠ 0 := by omega
    have hD0 : D ≠ 0 := by omega
    have hK : K ≠ 0 := by
      rintro rfl
      have h3 : N * S = 0 := by linear_combination -h2
      rcases mul_eq_zero.mp h3 with h | h
      · exact hN0 h
      · exact hS0 h
    have hSL : S + L ≠ 0 := by
      intro h
      rw [h] at h2
      have h3 : N * S = 0 := by linear_combination -h2
      rcases mul_eq_zero.mp h3 with h | h
      · exact hN0 h
      · exact hS0 h
    have h4 : K * D = S * (S * (K - 1) + L) := by
      have h5 : (D * (S + L)) * (K * D - S * (S * (K - 1) + L)) = 0 := by
        linear_combination (-S) * h1 + (D - S ^ 2) * h2 + (-S * D) * hL2
      rcases mul_eq_zero.mp h5 with h | h
      · exact absurd h (mul_ne_zero hD0 hSL)
      · linarith
    refine ⟨hL, hSpos, hK, h4, ?_⟩
    have h6 : S * (N - (S + L) * (S * (K - 1) + L)) = 0 := by
      linear_combination -h2 + (S + L) * h4
    rcases mul_eq_zero.mp h6 with h | h
    · exact absurd h hS0
    · linarith
