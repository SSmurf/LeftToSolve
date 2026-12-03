import OMAStatements.S_mo_364814
import Mathlib

open OMA.S_mo_364814 in
theorem OMA.solution : type_of% @OMA.S_mo_364814.main := by
  intro c p
  refine ⟨p.natDegree + 1, ?_⟩
  have h : ∀ n : ℕ, ∀ q : Polynomial (Polynomial ℂ),
      (fun x : Polynomial (Polynomial ℂ) => Polynomial.C c * Polynomial.derivative x)^[n] q =
        Polynomial.C (c ^ n) * Polynomial.derivative^[n] q := by
    intro n
    induction n with
    | zero => intro q; simp
    | succ n ih =>
      intro q
      rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply,
        Polynomial.iterate_derivative_C_mul, pow_succ, Polynomial.C_mul, mul_assoc]
  rw [h, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), mul_zero]
