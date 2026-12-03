import OMAStatements.S_mo_431654
import Mathlib

open OMA.S_mo_431654 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431654.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
  have hA : IsUnit A.det := by
    have : A.det = -1 := by simp [A, Matrix.det_fin_two]
    rw [this]; exact isUnit_one.neg
  have hA2 : ∃ k : ℕ, 0 < k ∧ A ^ k = 1 := ⟨2, by norm_num, by
    rw [pow_two]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]⟩
  obtain ⟨H, hH⟩ := h 2 A hA hA2
  let Bm : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 1, -2]
  let Bi : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 1/2; 1/4, -1/4]
  let B : GL (Fin 2) ℚ := ⟨Bm, Bi,
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Bm, Bi, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Bm, Bi, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  have eB : (B : Matrix (Fin 2) (Fin 2) ℚ) = Bm := rfl
  have eBi : ((B⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = Bi := rfl
  have hB : B ∈ G A := by
    show lat (A.map (Int.cast : ℤ → ℚ) * (B : Matrix (Fin 2) (Fin 2) ℚ))
      = lat (B : Matrix (Fin 2) (Fin 2) ℚ)
    rw [eB]
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨![v 0, - v 1], ?_⟩
      funext i
      fin_cases i <;>
        simp [A, Bm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    · rintro ⟨v, rfl⟩
      refine ⟨![v 0, - v 1], ?_⟩
      funext i
      fin_cases i <;>
        simp [A, Bm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  have hB' : B ∈ H := by rw [← SetLike.mem_coe, hH]; exact hB
  have hBi : B⁻¹ ∈ G A := by rw [← hH]; exact H.inv_mem hB'
  have hl : lat (A.map (Int.cast : ℤ → ℚ) * ((B⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ))
      = lat ((B⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := hBi
  rw [eBi] at hl
  have hmem : (![1/4, 1/2] : Fin 2 → ℚ) ∈ lat (A.map (Int.cast : ℤ → ℚ) * Bi) := by
    refine ⟨![1, 0], ?_⟩
    funext i
    fin_cases i <;>
      simp [A, Bi, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  rw [hl] at hmem
  obtain ⟨v, hv⟩ := hmem
  have h0 := congrFun hv 0
  simp [Bi, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  have h1 : (2 : ℚ) * ((v 0 + v 1 : ℤ) : ℚ) = 1 := by push_cast; linarith
  have h2 : (2 : ℤ) * (v 0 + v 1) = 1 := by exact_mod_cast h1
  omega
