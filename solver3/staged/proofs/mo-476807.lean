import OMAStatements.S_mo_476807
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476807.main) := by
  intro h
  have hdet : Matrix.det (!![0, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
    simp [Matrix.det_fin_three]
  obtain ⟨A, hA, C, hC, hg⟩ := h ℂ 3 {0} {1} (by intro k hk; simp; omega)
    ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], hdet⟩
  have hA02 := hA 0 2 (by decide) ⟨1, by simp⟩
  have hA12 := hA 1 2 (by decide) ⟨1, by simp⟩
  have hC10 := hC 1 0 (by decide) ⟨0, by simp⟩
  have hC20 := hC 2 0 (by decide) ⟨0, by simp⟩
  have hm : (!![0, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ)
      = (A : Matrix (Fin 3) (Fin 3) ℂ) * (C : Matrix (Fin 3) (Fin 3) ℂ) := by
    have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) ℂ =>
      (M : Matrix (Fin 3) (Fin 3) ℂ)) hg
    simpa using this
  have e00 := congrFun (congrFun hm 0) 0
  have e10 := congrFun (congrFun hm 1) 0
  have e20 := congrFun (congrFun hm 2) 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, hC10, hC20] at e00 e10 e20
  have hAdet := A.det_coe
  rw [Matrix.det_fin_three] at hAdet
  have hc : (C : Matrix (Fin 3) (Fin 3) ℂ) 0 0 ≠ 0 := by
    intro h0
    rw [h0] at e20
    simp at e20
  have a00 : (A : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 0 := by
    rcases e00 with h0 | h0
    · exact h0
    · exact absurd h0 hc
  have a10 : (A : Matrix (Fin 3) (Fin 3) ℂ) 1 0 = 0 := by
    rcases e10 with h0 | h0
    · exact h0
    · exact absurd h0 hc
  rw [a00, a10, hA02, hA12] at hAdet
  simp at hAdet
