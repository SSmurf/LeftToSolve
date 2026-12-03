import OMAStatements.S_mo_500098
import Mathlib

namespace OMA.Aux500098

def Am : Matrix (Fin 2) (Fin 2) ℤ := !![-26, 15; 45, -26]
def Bm : Matrix (Fin 2) (Fin 2) ℤ := !![-26, -15; -45, -26]

def A : GL (Fin 2) ℤ := ⟨Am, Bm, by decide, by decide⟩

lemma hA : Am.map (Int.castRingHom (ZMod 15)) = (4 : ZMod 15) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) := by
  decide

lemma hB : Bm.map (Int.castRingHom (ZMod 15)) = (4 : ZMod 15) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) := by
  decide

end OMA.Aux500098

open OMA.Aux500098 in
theorem OMA.solution : type_of% @OMA.S_mo_500098.main := by
  refine ⟨A, ?_, ?_⟩
  · intro X
    show (Am * X * Bm).map (Int.castRingHom (ZMod 15)) = X.map (Int.castRingHom (ZMod 15))
    rw [Matrix.map_mul, Matrix.map_mul, hA, hB, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    have : (4 : ZMod 15) * 4 = 1 := by decide
    rw [this, one_smul]
  · intro B hB
    constructor
    · rintro rfl
      have h0 := congrFun (congrFun hB 0) 0
      revert h0
      show ¬ (((-26 : ℤ) : ZMod 15) = 1)
      decide
    · rintro rfl
      have h0 := congrFun (congrFun hB 0) 0
      revert h0
      show ¬ (((-(-26) : ℤ) : ZMod 15) = 1)
      decide
