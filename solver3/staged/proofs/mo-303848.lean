import OMAStatements.S_mo_303848
import Mathlib

namespace OMA.S_mo_303848.Proof

open OMA.S_mo_303848 Matrix

lemma mirror_sq {K : Type} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (h : IsMirror A) :
    A * A = 1 := by
  obtain ⟨v, hv, rfl⟩ := h
  have hP : vecMulVec v v * vecMulVec v v = vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, hv, one_smul]
  rw [two_smul]
  simp only [sub_mul, mul_sub, add_mul, mul_add, mul_one, one_mul, hP]
  abel

lemma mirror_symm {K : Type} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (h : IsMirror A) :
    Aᵀ = A := by
  obtain ⟨v, -, rfl⟩ := h
  simp [transpose_sub, transpose_smul]

lemma mirror_det {A : Matrix (Fin 2) (Fin 2) ℝ} (h : IsMirror A) : A.det = -1 := by
  obtain ⟨v, hv, rfl⟩ := h
  simp only [dotProduct, Fin.sum_univ_two] at hv
  rw [det_fin_two]
  simp [vecMulVec_apply]
  linear_combination (-2 : ℝ) * hv

lemma two_dim (M : Matrix (Fin 2) (Fin 2) ℝ) (hO : Mᵀ * M = 1) (hd : M.det = -1) :
    M * M = 1 := by
  have e01 := congrFun (congrFun hO 0) 1
  have e11 := congrFun (congrFun hO 1) 1
  simp [mul_apply, Fin.sum_univ_two] at e01 e11
  rw [det_fin_two] at hd
  have hps : M 0 0 + M 1 1 = 0 := by
    linear_combination (- M 0 0) * e11 + M 0 1 * e01 + M 1 1 * hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * hps - hd
  · linear_combination M 0 1 * hps
  · linear_combination M 1 0 * hps
  · linear_combination M 1 1 * hps - hd

end OMA.S_mo_303848.Proof

open OMA.S_mo_303848 OMA.S_mo_303848.Proof Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_303848.main := by
  constructor
  · intro a b c ha hb hc
    have h := two_dim (a*b*c) (by
        rw [transpose_mul, transpose_mul, mirror_symm ha, mirror_symm hb, mirror_symm hc]
        calc c * (b * a) * (a * b * c) = c * (b * (a * a) * b) * c := by simp only [mul_assoc]
          _ = 1 := by rw [mirror_sq ha, mul_one, mirror_sq hb, mul_one, mirror_sq hc])
      (by rw [det_mul, det_mul, mirror_det ha, mirror_det hb, mirror_det hc]; norm_num)
    simpa only [mul_assoc] using h
  · intro p _ n
    refine ⟨Fintype.card (Matrix (Fin n) (Fin n) (ZMod p))ˣ, Fintype.card_pos, fun a b ha hb => ?_⟩
    let u : (Matrix (Fin n) (Fin n) (ZMod p))ˣ := ⟨a * b, b * a,
      by rw [mul_assoc, ← mul_assoc b, mirror_sq hb, one_mul, mirror_sq ha],
      by rw [mul_assoc, ← mul_assoc a, mirror_sq ha, one_mul, mirror_sq hb]⟩
    have h1 : u ^ Fintype.card (Matrix (Fin n) (Fin n) (ZMod p))ˣ = 1 := pow_card_eq_one
    have h2 := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
    exact h2
