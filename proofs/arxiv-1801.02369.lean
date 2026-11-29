import OMAStatements.S_arxiv_1801_02369
import Mathlib

open OMA.S_arxiv_1801_02369 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_02369.main := by
  intro R _ _ _ W u v _ _
  constructor
  · rintro ⟨h, -, -, hh⟩
    have := congrFun (congrFun hh 0) 0
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at this
    simp [differential] at this
    exact ⟨h 0 1, h 1 0, by linear_combination this⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨!![0, a; b, 0], by simp, by simp, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [differential] <;> linear_combination hab
