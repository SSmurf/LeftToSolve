import OMAStatements.S_mo_498613
import Mathlib

namespace OMA.Aux498613

open OMA.S_mo_498613

noncomputable def g (x : ℂ) : ℝ := Real.sqrt ‖x‖

theorem g_zero : g 0 = 0 := by simp [g]

theorem g_nonneg (x : ℂ) : 0 ≤ g x := Real.sqrt_nonneg _

theorem g_add (x y : ℂ) : g (x + y) ≤ g x + g y := by
  unfold g
  have h1 : Real.sqrt ‖x + y‖ ≤ Real.sqrt (‖x‖ + ‖y‖) := Real.sqrt_le_sqrt (norm_add_le x y)
  have h2 : Real.sqrt (‖x‖ + ‖y‖) ≤ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have a := Real.sq_sqrt (norm_nonneg x)
    have b := Real.sq_sqrt (norm_nonneg y)
    nlinarith [mul_nonneg (Real.sqrt_nonneg ‖x‖) (Real.sqrt_nonneg ‖y‖)]
  exact h1.trans h2

theorem g_mul (x y : ℂ) : g (x * y) = g x * g y := by
  unfold g
  rw [norm_mul, Real.sqrt_mul (norm_nonneg x)]

theorem Z_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Z A = ∑ i, ∑ j, g (A i j) := rfl

theorem Z_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ Z A := by
  rw [Z_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => g_nonneg _

theorem Z_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Z (A * B) ≤ Z A * Z B := by
  rw [Z_eq, Z_eq, Z_eq]
  have h1 : ∀ i j, g ((A * B) i j) ≤ ∑ k, g (A i k) * g (B k j) := by
    intro i j
    rw [Matrix.mul_apply]
    have := Finset.le_sum_of_subadditive g g_zero.le g_add Finset.univ (fun k => A i k * B k j)
    simpa [g_mul] using this
  calc ∑ i, ∑ j, g ((A * B) i j) ≤ ∑ i, ∑ j, ∑ k, g (A i k) * g (B k j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = ∑ i, ∑ k, g (A i k) * ∑ j, g (B k j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, g (A i k) * ∑ l, ∑ j, g (B l j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (g_nonneg _)
        exact Finset.single_le_sum (f := fun l => ∑ j, g (B l j))
          (fun l _ => Finset.sum_nonneg fun j _ => g_nonneg _) (Finset.mem_univ k)
    _ = (∑ i, ∑ k, g (A i k)) * ∑ l, ∑ j, g (B l j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]

theorem Z_one (n : ℕ) : Z (1 : Matrix (Fin n) (Fin n) ℂ) = n := by
  rw [Z_eq]
  have : ∀ i : Fin n, ∑ j, g ((1 : Matrix (Fin n) (Fin n) ℂ) i j) = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [g]
    · intro j _ hji
      simp [g, Matrix.one_apply_ne (Ne.symm hji)]
    · simp
  simp [this]

end OMA.Aux498613

open OMA.Aux498613 OMA.S_mo_498613 in
theorem OMA.solution : type_of% @OMA.S_mo_498613.main := by
  intro n A B c
  refine ⟨?_, ?_, Z_mul A B, ?_⟩
  · rw [Z_eq, Z_eq, Z_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => g_add _ _
  · rw [Z_eq, Z_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, g_mul]
    rfl
  · intro h
    have := Z_mul A B
    rw [h, Z_one] at this
    exact this
