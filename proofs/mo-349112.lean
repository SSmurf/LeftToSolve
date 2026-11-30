import OMAStatements.S_mo_349112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_349112.main := by
  intro p k h
  show Polynomial.X ^ (k + 1) ∣ p
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  have h1 := h d (by omega)
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast Nat.factorial_ne_zero d)
