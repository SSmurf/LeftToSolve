import OMAStatements.S_arxiv_2404_13717
import Mathlib

open OMA.S_arxiv_2404_13717 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_13717.main := by
  intro η
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x
    ext i
    fin_cases i <;> simp [R]
  · intro x
    ext i
    fin_cases i <;> simp [F, R]
  · intro x
    have h0 : HasFDerivAt (fun y : Fin 4 → ℝ => y 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
      hasFDerivAt_apply 0 x
    have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => y 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
      hasFDerivAt_apply 1 x
    have h2 : HasFDerivAt (fun y : Fin 4 → ℝ => y 2) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) x :=
      hasFDerivAt_apply 2 x
    have h3 : HasFDerivAt (fun y : Fin 4 → ℝ => y 3) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x :=
      hasFDerivAt_apply 3 x
    have h := (((((h0.pow 2).const_mul (1 / 2)).sub ((h0.pow 3).const_mul (1 / 3))).sub
      ((h1.pow 2).const_mul (η / 2))).add (h1.mul h3)).sub ((h2.pow 2).const_mul (1 / 2))
    have hH : HasFDerivAt (H η) _ x := h
    rw [hH.fderiv]
    simp [F]
    ring
  · intro x
    constructor
    · intro h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      have e3 := congrFun h 3
      simp [F] at e0 e1 e2 e3
      rw [e1] at e3
      have h01 : x 0 * (x 0 - 1) = 0 := by linear_combination e3
      rcases mul_eq_zero.mp h01 with hx | hx
      · left
        ext i
        fin_cases i <;> simp [hx, e0, e1, e2]
      · right
        have hx1 : x 0 = 1 := by linarith
        ext i
        fin_cases i <;> simp [hx1, e0, e1, e2]
    · rintro (rfl | rfl)
      · ext i
        fin_cases i <;> simp [F]
      · ext i
        fin_cases i <;> simp [F]
  · simp [H]
  · simp [H]
    norm_num
  · simp [H]
    norm_num
