import OMAStatements.S_mo_439600
import Mathlib

namespace OMA.Aux439600

abbrev G := GL (Fin 2) (ZMod 3)

def E1 : G := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by decide, by decide⟩
def E2 : G := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by decide, by decide⟩
def D : G := ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩

lemma sq3 : ∀ a : ZMod 3, a ≠ 0 → a * a = 1 := by decide

lemma center_det (z : G) (hz : z ∈ Subgroup.center G) :
    Matrix.GeneralLinearGroup.det z = 1 := by
  rw [Subgroup.mem_center_iff] at hz
  have m1 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * (z : Matrix (Fin 2) (Fin 2) (ZMod 3))
      = (z : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![1, 1; 0, 1] :=
    congrArg (fun g : G => (g : Matrix (Fin 2) (Fin 2) (ZMod 3))) (hz E1)
  have m2 : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * (z : Matrix (Fin 2) (Fin 2) (ZMod 3))
      = (z : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![1, 0; 1, 1] :=
    congrArg (fun g : G => (g : Matrix (Fin 2) (Fin 2) (ZMod 3))) (hz E2)
  have a1 := congrFun (congrFun m1 0) 0
  have a2 := congrFun (congrFun m1 0) 1
  have a3 := congrFun (congrFun m2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
  apply Units.ext
  show (z : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1
  have hunit : IsUnit (z : Matrix (Fin 2) (Fin 2) (ZMod 3)).det :=
    (Matrix.GeneralLinearGroup.det z).isUnit
  rw [Matrix.det_fin_two] at hunit ⊢
  rw [a1, a3] at hunit ⊢
  have a2' : (z : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 1 = (z : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 := by
    rw [a3] at a2
    simpa using a2
  rw [a2'] at hunit ⊢
  simp only [mul_zero, zero_mul, sub_zero] at hunit ⊢
  exact sq3 _ (fun h0 => by rw [h0] at hunit; simp at hunit)

end OMA.Aux439600

open OMA.Aux439600 in
theorem OMA.solution : type_of% @OMA.S_mo_439600.main := by
  intro htop
  let φ : G ⧸ Subgroup.center G →* (ZMod 3)ˣ :=
    QuotientGroup.lift (Subgroup.center G) Matrix.GeneralLinearGroup.det
      (fun z hz => MonoidHom.mem_ker.mpr (center_det z hz))
  have hle : commutator (G ⧸ Subgroup.center G) ≤ φ.ker := Abelianization.commutator_subset_ker φ
  rw [htop] at hle
  have h := hle (Subgroup.mem_top (QuotientGroup.mk D))
  rw [MonoidHom.mem_ker] at h
  have h2 : φ (QuotientGroup.mk D) = Matrix.GeneralLinearGroup.det D := rfl
  rw [h2] at h
  have h3 := congrArg Units.val h
  revert h3
  show ¬ ((!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1)
  rw [Matrix.det_fin_two]
  decide
