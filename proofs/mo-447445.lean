import OMAStatements.S_mo_447445
import Mathlib

namespace OMA.Aux447445

lemma choose_step (r : ℚ) (n : ℕ) :
    ((n : ℚ) + 1) * Ring.choose r (n + 1) = (r - n) * Ring.choose r n := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (n + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose r n
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, h2] at h1
  simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_one, pow_zero, mul_one,
    Nat.cast_add, Nat.cast_one] at h1
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  linarith

lemma v_step (n : ℕ) :
    ((n : ℚ) + 1) * OMA.S_mo_447445.v (n + 1) = (9 * n + 6) * OMA.S_mo_447445.v n := by
  unfold OMA.S_mo_447445.v
  have h := choose_step (-2 / 3) n
  rw [pow_succ]
  linear_combination ((-9 : ℚ) ^ n * (-9)) * h

end OMA.Aux447445

theorem OMA.solution : type_of% @OMA.S_mo_447445.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have E1 := OMA.Aux447445.v_step (m + 1)
  have E2 := OMA.Aux447445.v_step m
  simp only [Nat.add_sub_cancel]
  push_cast at E1 ⊢
  linear_combination ((m : ℚ) + 1 + 1) ^ 4 * E1
    - 3 * ((m : ℚ) + 1) ^ 3 * (3 * ((m : ℚ) + 1) + 1) * E2
