import OMAStatements.S_mo_499840
import Mathlib

namespace OMA.Aux499840

lemma real_part (P Q : Matrix (Fin 4) (Fin 4) ℝ) (hPQ : P * Q = 1)
    (hset : {N | ∃ a b c : ℝ, N = P * !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] * Q} =
      {N | ∃ a b c : ℝ, N = !![0, a, b, c; 0, 0, 0, b; 0, 0, 0, a; 0, 0, 0, 0]}) : False := by
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have key : ∀ a' b' : ℝ, a' * b' = 0 → ∃ c : ℝ,
      (!![0, a', b', 0; 0, 0, 0, b'; 0, 0, 0, a'; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ)
        = c • (P * !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] * Q) := by
    intro a' b' hab
    have hmem : (!![0, a', b', 0; 0, 0, 0, b'; 0, 0, 0, a'; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ)
        ∈ {N | ∃ a b c : ℝ, N = !![0, a, b, c; 0, 0, 0, b; 0, 0, 0, a; 0, 0, 0, 0]} :=
      ⟨a', b', 0, rfl⟩
    rw [← hset] at hmem
    obtain ⟨a, b, c, h⟩ := hmem
    have hN : (!![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ)
        = Q * !![0, a', b', 0; 0, 0, 0, b'; 0, 0, 0, a'; 0, 0, 0, 0] * P := by
      rw [h]
      simp only [Matrix.mul_assoc]
      rw [hQP, Matrix.mul_one, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
    have hsq1 : (!![0, a', b', 0; 0, 0, 0, b'; 0, 0, 0, a'; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ)
        * !![0, a', b', 0; 0, 0, 0, b'; 0, 0, 0, a'; 0, 0, 0, 0] = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
    have hsq : (!![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ)
        * !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] = 0 := by
      rw [hN]
      have : Q * !![0, a', b', 0; 0, 0, 0, b'; 0, 0, 0, a'; 0, 0, 0, 0] * P
          * (Q * !![0, a', b', 0; 0, 0, 0, b'; 0, 0, 0, a'; 0, 0, 0, 0] * P)
          = Q * (!![0, a', b', 0; 0, 0, 0, b'; 0, 0, 0, a'; 0, 0, 0, 0] * (P * Q)
            * !![0, a', b', 0; 0, 0, 0, b'; 0, 0, 0, a'; 0, 0, 0, 0]) * P := by
        simp only [Matrix.mul_assoc]
      rw [this, hPQ, Matrix.mul_one, hsq1, Matrix.mul_zero, Matrix.zero_mul]
    have h03 := congrFun (congrFun hsq 0) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h03
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    refine ⟨c, ?_⟩
    rw [h, ha, hb]
    have : (!![0, 0, 0, c; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ)
        = c • !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨c1, h1⟩ := key 1 0 (by norm_num)
  obtain ⟨c2, h2⟩ := key 0 1 (by norm_num)
  have e1 := congrFun (congrFun h1 0) 1
  have e2 := congrFun (congrFun h1 0) 2
  have e3 := congrFun (congrFun h2 0) 2
  simp only [Matrix.smul_apply, smul_eq_mul] at e1 e2 e3
  generalize (P * !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] * Q
    : Matrix (Fin 4) (Fin 4) ℝ) 0 1 = m1 at e1
  generalize (P * !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] * Q
    : Matrix (Fin 4) (Fin 4) ℝ) 0 2 = m2 at e2 e3
  simp at e1 e2 e3
  rcases e2 with hc | hm
  · rw [hc] at e1
    simp at e1
  · rw [hm] at e3
    simp at e3

end OMA.Aux499840

open OMA.Aux499840 in
theorem OMA.solution : type_of% @OMA.S_mo_499840.main := by
  refine ⟨fun ⟨P, Q, hPQ, hset⟩ => real_part P Q hPQ hset, ?_⟩
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hconj : ∀ a b c : ℂ,
      (!![2, 0, 0, 0; 0, 1, Complex.I, 0; 0, 1, -Complex.I, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℂ)
        * !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0]
        * !![1 / 2, 0, 0, 0; 0, 1 / 2, 1 / 2, 0; 0, -Complex.I / 2, Complex.I / 2, 0; 0, 0, 0, 1]
      = !![0, a - Complex.I * b, a + Complex.I * b, 2 * c; 0, 0, 0, a + Complex.I * b;
          0, 0, 0, a - Complex.I * b; 0, 0, 0, 0] := by
    intro a b c
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  refine ⟨!![2, 0, 0, 0; 0, 1, Complex.I, 0; 0, 1, -Complex.I, 0; 0, 0, 0, 1],
    !![1 / 2, 0, 0, 0; 0, 1 / 2, 1 / 2, 0; 0, -Complex.I / 2, Complex.I / 2, 0; 0, 0, 0, 1], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      first | linear_combination (-1 / 2 : ℂ) * hI | linear_combination (1 / 2 : ℂ) * hI
  · ext N
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, c, rfl⟩
      exact ⟨a - Complex.I * b, a + Complex.I * b, 2 * c, hconj a b c⟩
    · rintro ⟨a', b', c', rfl⟩
      refine ⟨(a' + b') / 2, Complex.I * (a' - b') / 2, c' / 2, ?_⟩
      rw [hconj]
      have e1 : (a' + b') / 2 - Complex.I * (Complex.I * (a' - b') / 2) = a' := by
        linear_combination (-(a' - b') / 2) * hI
      have e2 : (a' + b') / 2 + Complex.I * (Complex.I * (a' - b') / 2) = b' := by
        linear_combination ((a' - b') / 2) * hI
      have e3 : 2 * (c' / 2) = c' := by ring
      rw [e1, e2, e3]
