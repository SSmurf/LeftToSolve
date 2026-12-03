import OMAStatements.S_mo_2234
import Mathlib

namespace OMA.S_mo_2234.Proof

open OMA.S_mo_2234 Matrix

theorem H_eq {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (C : Finset (Fin p))
    (e : Fin k ≃ {x // x ∈ C}) :
    H X C = ((XC X C).submatrix id e) *
      (((XC X C).submatrix id e)ᵀ * ((XC X C).submatrix id e))⁻¹ *
      ((XC X C).submatrix id e)ᵀ := by
  unfold H
  rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ e id e Function.bijective_id,
    Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

def X0 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 0, 1; 0, 0]

def y0 : Fin 3 → ℝ := ![0, 1, 0]

def e1 : Fin 1 ≃ {x // x ∈ ({0} : Finset (Fin 2))} where
  toFun _ := ⟨0, by simp⟩
  invFun _ := 0
  left_inv x := Subsingleton.elim _ _
  right_inv x := by
    obtain ⟨x, hx⟩ := x
    simp at hx
    subst hx
    rfl

def e2 : Fin 2 ≃ {x // x ∈ (insert 1 {0} : Finset (Fin 2))} where
  toFun x := ⟨x, by fin_cases x <;> simp⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem hB1 : (XC X0 {0}).submatrix id e1 = !![1; 0; 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem hB2 : (XC X0 (insert 1 {0})).submatrix id e2 = X0 := by
  ext i j
  rfl

theorem hH1 : H X0 {0} = !![1, 0, 0; 0, 0, 0; 0, 0, 0] := by
  rw [H_eq X0 {0} e1, hB1]
  have g : (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ)ᵀ *
      (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [g, inv_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem hH2 : H X0 (insert 1 {0}) = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
  rw [H_eq X0 _ e2, hB2]
  have g : X0ᵀ * X0 = !![1, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [X0, Matrix.mul_apply, Fin.sum_univ_three]; try norm_num)
  have ginv : (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![2, -1; -1, 1] :=
    Matrix.inv_eq_right_inv (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  rw [g, ginv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [X0, Matrix.mul_apply, Fin.sum_univ_two]; try norm_num)

theorem hRSS1 : RSS X0 y0 {0} = 1 := by
  simp [RSS, hH1, y0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply]

theorem hRSS2 : RSS X0 y0 (insert 1 {0}) = 0 := by
  simp [RSS, hH2, y0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply]

theorem hV : V X0 y0 {0} 1 = ![0, 1 / 2, 0] := by
  ext i
  simp only [V, hH1]
  fin_cases i <;>
    (simp [X0, y0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply]; try norm_num)

theorem hli : LinearIndependent ℝ (Matrix.transpose X0) := by
  refine linearIndependent_fin2.2 ⟨?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [X0, Matrix.transpose_apply] at h0
  · intro a h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [X0, Matrix.transpose_apply] at h0 h1
    linarith

end OMA.S_mo_2234.Proof

open OMA.S_mo_2234 OMA.S_mo_2234.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_2234.main) := by
  intro h
  have h1 := h 3 2 X0 y0 (by norm_num) hli {0} 1 (by decide) (by
    intro j' hj'
    have h2 : j' = 1 := by
      fin_cases j'
      · simp at hj'
      · rfl
    rw [h2])
  rw [hRSS1, hRSS2, hV] at h1
  simp [dotProduct, Fin.sum_univ_three] at h1
  norm_num at h1
