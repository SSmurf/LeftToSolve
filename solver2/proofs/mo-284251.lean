import OMAStatements.S_mo_284251
import Mathlib

namespace OMA.Aux284251
open OMA.S_mo_284251

def Cm : Matrix (Fin 5) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

def Dm : Matrix (Fin 4) (Fin 5) ℚ :=
  !![1, 1, 0, 0, 0;
     1, 2, 1, 0, 0;
     0, 1, 0, 1, 0;
     0, 0, 1, 0, 1]

def Em : Matrix (Fin 4) (Fin 5) ℚ :=
  !![2, -1, 0, 0, 1;
     -1, 1, 0, 0, -1;
     0, 0, 0, 0, 1;
     1, -1, 1, 0, 1]

def Fm : Matrix (Fin 5) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

lemma fact : A.submatrix Fin.succ Fin.castSucc = Cm * Dm := by decide +kernel

lemma inv : Em * (A.submatrix Fin.succ Fin.castSucc) * Fm = 1 := by decide +kernel

end OMA.Aux284251

open OMA.S_mo_284251 OMA.Aux284251 in
theorem OMA.solution : type_of% @OMA.S_mo_284251.main := by
  apply le_antisymm
  · rw [fact]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · have h1 : (1 : Matrix (Fin 4) (Fin 4) ℚ).rank = 4 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    rw [← h1, ← inv]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
