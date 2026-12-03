import OMAStatements.S_mo_427691
import Mathlib

namespace OMA.S_mo_427691.Proof
open OMA.S_mo_427691 Matrix

def av : Fin 2 → ℝ := ![2, 1]
def bv : Fin 2 → ℝ := ![1, 1]
noncomputable def w : ℂ := ⟨3 / 5, 4 / 5⟩
def X : M := diagonal (fun i => ((av i : ℝ) : ℂ))
noncomputable def Y : M := diagonal ![1, w]

theorem w_normSq : Complex.normSq w = 1 := by
  norm_num [Complex.normSq_apply, w]

theorem unit_one : Unitary (1 : M) := by
  constructor <;> simp

theorem unit_Y : Unitary Y := by
  have h1 : (starRingEnd ℂ) w * w = 1 := by
    rw [mul_comm, Complex.mul_conj, w_normSq]
    simp
  have h2 : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj, w_normSq]
    simp
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, Matrix.mul_apply, Matrix.diagonal_apply, h1]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, Matrix.mul_apply, Matrix.diagonal_apply, h2]

theorem Db_one : (diagonal (fun i => ((bv i : ℝ) : ℂ)) : M) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bv]

theorem Da_herm : (diagonal (fun i => ((av i : ℝ) : ℂ)) : M)ᴴ = diagonal (fun i => ((av i : ℝ) : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [av, Matrix.conjTranspose_apply]

theorem herm (X Y U V D : M) (hV : Vᴴ * V = 1) (hD : Dᴴ = D) (hX : X = U * D * Vᴴ)
    (hY : Y = U * 1 * Vᴴ) : (X * Yᴴ)ᴴ = X * Yᴴ := by
  subst hX hY
  have e : U * D * Vᴴ * (U * 1 * Vᴴ)ᴴ = U * D * Uᴴ := by
    rw [Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc (U * D), ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  rw [e, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hD, Matrix.mul_assoc]

theorem spec1 : SpectralValue (X - Y) 1 := by
  have hn : Complex.normSq (1 - w) = 4 / 5 := by
    norm_num [Complex.normSq_apply, w]
  refine ⟨by norm_num, ?_, ![1, 0], ?_, ?_⟩
  · intro v
    have h0 := Complex.normSq_nonneg (v 1)
    simp [normSq, X, Y, av, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.sub_apply]
    have e : Complex.normSq ((2 : ℂ) - 1) = 1 := by norm_num
    rw [e, hn]
    nlinarith [Complex.normSq_nonneg (v 0)]
  · simp [normSq, Fin.sum_univ_two]
  · simp [normSq, X, Y, av, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.sub_apply]
    norm_num

theorem spec2 : SpectralValue (diagonal (fun i => ((av i - bv i : ℝ) : ℂ)) : M) 1 := by
  refine ⟨by norm_num, ?_, ![1, 0], ?_, ?_⟩
  · intro v
    have h0 := Complex.normSq_nonneg (v 1)
    simp [normSq, av, bv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]
    have e : Complex.normSq ((2 : ℂ) - 1) = 1 := by norm_num
    rw [e]
    linarith
  · simp [normSq, Fin.sum_univ_two]
  · simp [normSq, av, bv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]
    norm_num

end OMA.S_mo_427691.Proof

open OMA.S_mo_427691 OMA.S_mo_427691.Proof Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_427691.main := by
  refine ⟨X, Y, av, bv, 1, by norm_num [av], by norm_num [av], by norm_num [bv], by norm_num [bv],
    ⟨1, 1, unit_one, unit_one, by simp [X]⟩, ⟨Y, 1, unit_Y, unit_one, by rw [Db_one]; simp⟩,
    spec1, spec2, ?_⟩
  rintro ⟨U, V, ⟨_, hV, hX⟩, ⟨_, _, hY⟩⟩
  rw [Db_one] at hY
  have hH := herm X Y U V _ hV.1 Da_herm hX hY
  have h11 := congrFun (congrFun hH 1) 1
  simp [X, Y, av, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at h11
  have := congrArg Complex.im h11
  norm_num [w] at this
