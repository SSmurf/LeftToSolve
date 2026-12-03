import OMAStatements.S_arxiv_2302_10378
import Mathlib

open OMA.S_arxiv_2302_10378 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10378.main := by
  have hdet2 : ∀ z : Fin 2 → ℝ, (M24 z).det = -(z 0 ^ 2 + z 1 ^ 2) := by
    intro z
    simp [M24, Matrix.det_fin_two]
    ring
  have hdet3 : ∀ z : Fin 3 → ℝ, (M37 z).det = (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 4 * z 2 ^ 4 := by
    intro z
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, M37, Fin.succAbove]
    ring
  refine ⟨fun z => ⟨?_, ?_, hdet2 z, ?_⟩, fun z => ⟨?_, ?_, hdet3 z, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    refine Or.inr ?_
    fin_cases i <;> fin_cases j <;>
      first
        | exact ⟨0, Or.inl rfl⟩ | exact ⟨1, Or.inl rfl⟩
        | exact ⟨0, Or.inr rfl⟩
  · intro hz
    rw [hdet2]
    intro h
    apply hz
    have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    funext i; fin_cases i
    · exact h0
    · exact h1
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    refine Or.inr ?_
    fin_cases i <;> fin_cases j <;>
      first
        | exact ⟨0, Or.inl rfl⟩ | exact ⟨1, Or.inl rfl⟩ | exact ⟨2, Or.inl rfl⟩
        | exact ⟨0, Or.inr rfl⟩ | exact ⟨1, Or.inr rfl⟩ | exact ⟨2, Or.inr rfl⟩
  · intro hz
    rw [hdet3]
    intro h
    apply hz
    have h2 : z 2 = 0 := by
      have : z 2 ^ 4 = 0 := by nlinarith [sq_nonneg (z 0 ^ 2 + z 1 ^ 2), sq_nonneg (z 2 ^ 2)]
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have h01 : z 0 ^ 2 + z 1 ^ 2 = 0 := by
      have : (z 0 ^ 2 + z 1 ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (z 0 ^ 2 + z 1 ^ 2), sq_nonneg (z 2 ^ 2)]
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    funext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro s x
    simp [Fin.sum_univ_succ, g, M37, Matrix.mulVec, dotProduct]
    ring
