import OMAStatements.S_mo_339869
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_339869.main := by
  intro k _ p hp _ F
  have hchar : CharP (DualNumber k) p :=
    charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom k k) TrivSqZeroExt.inl_injective p
  have hp2 : 2 ≤ p := hp.out.two_le
  have he2 : (C DualNumber.eps : MvPolynomial (Fin 3) (DualNumber k)) * C DualNumber.eps = 0 := by
    rw [← C_mul, DualNumber.eps_mul_eps, C_0]
  have hep : (C DualNumber.eps : MvPolynomial (Fin 3) (DualNumber k)) ^ p = 0 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp2
    rw [pow_add, pow_two, he2, zero_mul]
  have hpow : (X 1 + X 2 + C DualNumber.eps * X 1 * X 2 ^ p :
      MvPolynomial (Fin 3) (DualNumber k)) ^ p = X 1 ^ p + X 2 ^ p := by
    rw [add_pow_char, add_pow_char, mul_pow, mul_pow, hep]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [F]
    rw [hpow]
    linear_combination (X 0 * X 1 ^ p * X 2 ^ p) * he2
  · simp only [F]
    rw [zero_pow (by omega)]
    ring
  · simp only [F]
    ring
  · simp only [F]
    intro h
    have h1 := congrArg (MvPolynomial.aeval (R := DualNumber k)
      (fun i : Fin 3 => if i = 0 then (Polynomial.X : Polynomial (DualNumber k)) else 1)) h
    have h2 := congrArg (fun q : Polynomial (DualNumber k) => q.coeff 1) h1
    simp [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow] at h2
    have h3 := congrArg TrivSqZeroExt.snd (h2 (by omega))
    simp at h3
