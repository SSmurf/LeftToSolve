import OMAStatements.S_mo_293498
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293498.main) := by
  intro h
  obtain ⟨g, hg⟩ := h ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩ 2 (by norm_num)
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hm : (g : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
    have := congrArg (fun z : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      (z : Matrix (Fin 2) (Fin 2) ℤ)) hg
    simpa [pow_two] using this
  have e01 := congrFun (congrFun hm 0) 1
  have e10 := congrFun (congrFun hm 1) 0
  have e00 := congrFun (congrFun hm 0) 0
  have e11 := congrFun (congrFun hm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at e00 e01 e10 e11
  generalize (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a at *
  generalize (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = b at *
  generalize (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c at *
  generalize (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = d at *
  have hs : b * (a + d) = 1 := by linarith
  have hc : c * (a + d) = 0 := by linarith
  have hs' : a + d = 1 ∨ a + d = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hs with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inl h2
    · exact Or.inr h2
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 hc with h0 | h0
    · exact h0
    · rcases hs' with h1 | h1 <;> omega
  subst hc0
  have h4 : (a + d) ^ 2 = 4 := by nlinarith
  rcases hs' with h1 | h1 <;> rw [h1] at h4 <;> norm_num at h4
