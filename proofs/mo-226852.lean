import OMAStatements.S_mo_226852
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_226852.main := by
  intro n x hx k
  obtain ⟨R, hR⟩ : ∃ R : ℂ[X], R = ∏ j ∈ Finset.univ.erase k, (X - C (x j)) := ⟨_, rfl⟩
  have hP : (∏ j, (X - C (x j))) = (X - C (x k)) * R := by
    rw [hR, Finset.mul_prod_erase Finset.univ (fun j => X - C (x j)) (Finset.mem_univ k)]
  have hd1 : derivative ((X - C (x k)) * R) = R + (X - C (x k)) * derivative R := by
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hd2 : derivative (R + (X - C (x k)) * derivative R)
      = 2 * derivative R + (X - C (x k)) * derivative (derivative R) := by
    rw [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul]
    ring
  have hRd : eval (x k) (derivative R)
      = eval (x k) R * ∑ j ∈ Finset.univ.erase k, 1 / (x k - x j) := by
    rw [hR, derivative_prod_finset, eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : x k - x i ≠ 0 := by
      intro h
      have := hx (sub_eq_zero.mp h)
      exact (Finset.ne_of_mem_erase hi) this.symm
    rw [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_prod,
      ← Finset.mul_prod_erase (Finset.univ.erase k) _ hi]
    simp only [eval_sub, eval_X, eval_C]
    field_simp
  rw [hP, hd1, hd2]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    eval_ofNat]
  rw [hRd]
  ring
