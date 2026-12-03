import OMAStatements.S_mo_83911
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_83911.main := by
  intro K _ _
  refine ⟨?_, ?_, ?_⟩
  · intro M
    rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · refine ⟨!![1, 0; 0, 0], ?_⟩
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [Matrix.adjugate_fin_two] at h0
  · intro M
    have h1 : M * M.adjugate = algebraMap K (Matrix (Fin 2) (Fin 2) K) M.det := by
      rw [Matrix.mul_adjugate, Algebra.algebraMap_eq_smul_one]
    have h2 : M + M.adjugate = algebraMap K (Matrix (Fin 2) (Fin 2) K) M.trace := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [Matrix.charpoly_fin_two]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rw [← h1, ← h2, C_add, C_mul]
    have e : (X - C M) * (X - C M.adjugate)
        = X * X - X * C M.adjugate - C M * X + C M * C M.adjugate := by
      rw [sub_mul, mul_sub, mul_sub]; abel
    rw [e, Polynomial.X_mul_C, add_mul, sq]
    abel
