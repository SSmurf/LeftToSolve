import OMAStatements.S_mo_390802
import Mathlib

namespace OMA.Aux390802

open OMA.S_mo_390802

noncomputable def u (s : ℝ) : ℝ := (3 * Real.cos s + 4 * Real.sin s) / 5
noncomputable def w (s : ℝ) : ℝ := (4 * Real.cos s - 3 * Real.sin s) / 5
noncomputable def Am (s : ℝ) : Mat 3 3 := !![3, u s, w s; u s, 1, 0; w s, 0, 2]
noncomputable def Vm (s : ℝ) : Mat 3 2 := !![1, 0; 0, u s; 0, w s]
def xv : Fin 3 → ℝ := ![1, 0, 0]

theorem huw (s : ℝ) : u s * u s + w s * w s = 1 := by
  unfold u w
  have := Real.sin_sq_add_cos_sq s
  linear_combination this

theorem hu (s : ℝ) : HasDerivAt u ((-3 * Real.sin s + 4 * Real.cos s) / 5) s := by
  show HasDerivAt (fun s => (3 * Real.cos s + 4 * Real.sin s) / 5) _ s
  have := (((Real.hasDerivAt_cos s).const_mul 3).add ((Real.hasDerivAt_sin s).const_mul 4)).div_const 5
  exact HasDerivAt.congr_deriv (f := fun s => (3 * Real.cos s + 4 * Real.sin s) / 5) this (by ring)

theorem hw (s : ℝ) : HasDerivAt w ((-4 * Real.sin s - 3 * Real.cos s) / 5) s := by
  show HasDerivAt (fun s => (4 * Real.cos s - 3 * Real.sin s) / 5) _ s
  have := (((Real.hasDerivAt_cos s).const_mul 4).sub ((Real.hasDerivAt_sin s).const_mul 3)).div_const 5
  exact HasDerivAt.congr_deriv (f := fun s => (4 * Real.cos s - 3 * Real.sin s) / 5) this (by ring)

theorem posDef (s : ℝ) : (Am s).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Am, Matrix.conjTranspose_apply]
  · intro v hv
    have hq : star v ⬝ᵥ (Am s).mulVec v = (v 1 + u s * v 0) ^ 2 + 2 * (v 2 + w s * v 0 / 2) ^ 2
        + v 0 ^ 2 * (2 + w s ^ 2 / 2) := by
      simp [Am, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linear_combination (-(v 0) ^ 2) * huw s
    rw [hq]
    by_contra hneg
    have hneg' := not_lt.1 hneg
    have a1 := sq_nonneg (v 1 + u s * v 0)
    have a2 := sq_nonneg (v 2 + w s * v 0 / 2)
    have a3 : 0 ≤ v 0 ^ 2 * (w s ^ 2 / 2) := by positivity
    have a4 := sq_nonneg (v 0)
    have h0sq : v 0 ^ 2 = 0 := by nlinarith
    have h0 : v 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h0sq
    rw [h0] at hneg'
    have b1 := sq_nonneg (v 1)
    have b2 := sq_nonneg (v 2)
    have h1sq : v 1 ^ 2 = 0 := by nlinarith
    have h2sq : v 2 ^ 2 = 0 := by nlinarith
    have h1 : v 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h1sq
    have h2 : v 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2sq
    apply hv
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem lanczos (s : ℝ) : lanczosBasis (Am s) xv (Vm s) := by
  refine ⟨by simp [xv, Fin.sum_univ_three], ?_, ?_, ?_⟩
  · ext i j
    have := huw s
    fin_cases i <;> fin_cases j <;>
      simp [Vm, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  · intro j hj a
    have hj0 : j = 0 := Fin.ext hj
    subst hj0
    fin_cases a <;> simp [Vm, xv]
  · intro j hj
    have hj0 : j = 0 := Fin.ext (by simp; omega)
    subst hj0
    refine ⟨fun _ => 3, 1, one_pos, ?_⟩
    intro a
    have hI : Finset.Iic (0 : Fin 2) = {0} := by decide
    rw [hI, Finset.sum_singleton]
    fin_cases a <;> simp [Am, Vm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end OMA.Aux390802

open OMA.S_mo_390802 OMA.Aux390802 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390802.main) := by
  intro h
  have h1 := h 3 2 xv Am Vm 0 (Filter.Eventually.of_forall fun s => ⟨posDef s, lanczos s⟩)
    (by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Am] <;>
        first | exact (hu 0).differentiableAt | exact (hw 0).differentiableAt)
    (by
      intro a j
      fin_cases a <;> fin_cases j <;> simp [Vm] <;>
        first | exact (hu 0).differentiableAt | exact (hw 0).differentiableAt)
    1 1
  have hf : (fun s => ((Vm s).transpose * Am s * Vm s) 1 1) = fun s => u s ^ 2 + 2 * w s ^ 2 := by
    funext s
    simp [Vm, Am, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hd : HasDerivAt (fun s => u s ^ 2 + 2 * w s ^ 2)
      (2 * u 0 ^ (2 - 1) * ((-3 * Real.sin 0 + 4 * Real.cos 0) / 5)
        + 2 * (2 * w 0 ^ (2 - 1) * ((-4 * Real.sin 0 - 3 * Real.cos 0) / 5))) 0 := by
    have := ((hu 0).pow 2).add (((hw 0).pow 2).const_mul 2)
    exact HasDerivAt.congr_deriv (f := fun s => u s ^ 2 + 2 * w s ^ 2) this (by simp)
  rw [hf, hd.deriv] at h1
  have hr : ((Vm 0).transpose * Matrix.of (fun a b => deriv (fun s => Am s a b) 0) * Vm 0) 1 1 = 0 := by
    simp [Vm, Am, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hr] at h1
  simp [u, w] at h1
  norm_num at h1
