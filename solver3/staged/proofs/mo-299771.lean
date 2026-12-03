import OMAStatements.S_mo_299771
import Mathlib

namespace OMA.S_mo_299771.Proof

def A : Matrix (Fin 3) (Fin 4) ℕ := !![1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]
def B : Matrix (Fin 3) (Fin 4) ℕ := !![1, 1, 0, 0; 1, 0, 1, 0; 0, 1, 1, 0]

end OMA.S_mo_299771.Proof

open OMA.S_mo_299771.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299771.main) := by
  intro h
  have hA : ∀ i j, A i j ≤ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB : ∀ i j, B i j ≤ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hAB : A * A.transpose = B * B.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  obtain ⟨σ, hσ⟩ := h 3 4 A B hA hB hAB
  have h0 := hσ 0 3
  have h1 := hσ 1 3
  have h2 := hσ 2 3
  generalize σ 3 = x at h0 h1 h2
  fin_cases x <;> simp [A, B] at h0 h1 h2
