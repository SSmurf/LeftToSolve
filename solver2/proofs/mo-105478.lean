import OMAStatements.S_mo_105478
import Mathlib

namespace OMA.Aux105478

noncomputable def mm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)])
    (by intro x x' y; ext i; fin_cases i <;> simp <;> ring)
    (by intro c x y; ext i; fin_cases i <;> simp <;> ring)
    (by intro x y y'; ext i; fin_cases i <;> simp <;> ring)
    (by intro c x y; ext i; fin_cases i <;> simp <;> ring)

theorem mm_apply (x y : Fin 2 → ℝ) :
    mm x y = ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)] := rfl

theorem zero_of_sq (v : Fin 2 → ℝ) (h : v 0 ^ 2 + v 1 ^ 2 = 0) : v = 0 := by
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  ext i; fin_cases i
  · exact h0
  · exact h1

end OMA.Aux105478

open OMA.Aux105478 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105478.main) := by
  intro h
  have key := h 2 mm ?_ ?_
  · have h1 := key.1 ![0, 1] ![1, 0] ![1, 0]
    simp only [mm_apply] at h1
    have h2 := congrFun h1 1
    norm_num at h2
  · intro x y
    rw [mm_apply, mm_apply]
    ext i; fin_cases i <;> simp <;> ring
  · intro x y hxy
    rw [mm_apply] at hxy
    have hp : x 0 * y 0 - x 1 * y 1 = 0 := by simpa using congrFun hxy 0
    have hq : -(x 0 * y 1 + x 1 * y 0) = 0 := by simpa using congrFun hxy 1
    have hprod : (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) = 0 := by
      linear_combination (x 0 * y 0 - x 1 * y 1) * hp - (x 0 * y 1 + x 1 * y 0) * hq
    rcases mul_eq_zero.1 hprod with hx | hy
    · exact Or.inl (zero_of_sq x hx)
    · exact Or.inr (zero_of_sq y hy)
