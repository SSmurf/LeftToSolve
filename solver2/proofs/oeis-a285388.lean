import OMAStatements.S_oeis_a285388
import Mathlib

namespace OMA.Aux285388

lemma key (m : ℕ) : ∑ k ∈ Finset.range m, ((Nat.choose (2 * k) k : ℕ) : ℚ) / (4 : ℚ) ^ k
    = 2 * (m : ℚ) * ((Nat.choose (2 * m) m : ℕ) : ℚ) / (4 : ℚ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ m
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have hq : ((m : ℚ) + 1) * ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℚ)
        = 2 * (2 * (m : ℚ) + 1) * ((Nat.choose (2 * m) m : ℕ) : ℚ) := by exact_mod_cast h
    have h4 : (4 : ℚ) ^ m ≠ 0 := by positivity
    rw [pow_succ]
    push_cast
    field_simp
    linear_combination (-2 : ℚ) * hq

end OMA.Aux285388

open OMA.Aux285388 OMA.S_oeis_a285388 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285388.main := by
  intro n hn
  unfold sumA
  rw [key]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpos : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h4 : (4 : ℚ) ^ (n ^ 2) = 2 * (2 : ℚ) ^ (2 * n ^ 2 - 1) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    congr 1
    omega
  rw [h4]
  have h2 : (2 : ℚ) ^ (2 * n ^ 2 - 1) ≠ 0 := by positivity
  push_cast
  field_simp
