import Mathlib

/-!
Partial result. The question defines Z(A) = sum over i, j of |A i j|^(1/2) for an n x n real or
complex matrix A, notes it is not a norm, and asks (open-endedly) what its general properties are,
for references, and what can be said about Z of the inverse of A in terms of Z(A).
The Lean statement proves four basic properties for complex matrices: Z is subadditive,
Z(c A) = |c|^(1/2) Z(A) (so it is not homogeneous of degree one), Z is submultiplicative
for the matrix product, and hence Z(A) Z(B) >= n whenever A B = 1 (in particular for B the
inverse of A). It does not address the literature or sharper inverse bounds the question asks for.

Source: https://mathoverflow.net/questions/498613
-/

namespace OMA.S_mo_498613

/-- The entrywise quantity `Z(A) = ∑ i, ∑ j, |A i j|^(1/2)` of the question. -/
noncomputable def Z {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, Real.sqrt ‖A i j‖

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
    Z (A + B) ≤ Z A + Z B ∧ Z (c • A) = Real.sqrt ‖c‖ * Z A ∧
      Z (A * B) ≤ Z A * Z B ∧ (A * B = 1 → (n : ℝ) ≤ Z A * Z B) := by sorry

end OMA.S_mo_498613
