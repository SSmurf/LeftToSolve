import OMAStatements.S_mo_301969
import Mathlib

namespace OMA.Aux301969

open Finset

lemma F_eq (a b c : ℝ) (N : ℕ) (ha : (N : ℝ) = -a) (z : ℝ) :
    ordinaryHypergeometric a b c z =
      ∑ i ∈ Finset.range (N + 1), ordinaryHypergeometricCoefficient a b c i * z ^ i := by
  have h0 := congrFun (ordinaryHypergeometric_eq_tsum (𝔸 := ℝ) a b c) z
  rw [h0]
  simp only [smul_eq_mul]
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  intro i hi
  have hi' : N < i := by
    rw [Finset.mem_range, not_lt] at hi
    omega
  have h1 : (ascPochhammer ℝ i).eval a = 0 :=
    (ascPochhammer_eval_eq_zero_iff i a).2 ⟨N, hi', ha⟩
  rw [h1]
  simp

lemma int_prod (N M : ℕ) (c d : ℕ → ℝ) :
    ∫ z : ℝ in (0 : ℝ)..1,
        (∑ i ∈ Finset.range N, c i * z ^ i) * (∑ j ∈ Finset.range M, d j * z ^ j)
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, c i * d j / ((i : ℝ) + j + 1) := by
  have h : ∀ z : ℝ, (∑ i ∈ Finset.range N, c i * z ^ i) * (∑ j ∈ Finset.range M, d j * z ^ j) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (c i * d j) * z ^ (i + j) := by
    intro z
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, sub_zero, Nat.cast_add]
      ring
    · intro j _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro i _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

end OMA.Aux301969

open OMA.Aux301969 in
theorem OMA.solution : type_of% @OMA.S_mo_301969.main := by
  intro m n k hmn hk
  have h1 : ∀ z : ℝ, ordinaryHypergeometric ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) z =
      ∑ i ∈ Finset.range (n - m + 1),
        ordinaryHypergeometricCoefficient ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) i * z ^ i :=
    fun z => F_eq _ _ _ (n - m) (by rw [Nat.cast_sub hmn]; ring) z
  have h2 : ∀ z : ℝ, ordinaryHypergeometric ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) z =
      ∑ j ∈ Finset.range (k - (m + 1) + 1),
        ordinaryHypergeometricCoefficient ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) j * z ^ j :=
    fun z => F_eq _ _ _ (k - (m + 1)) (by rw [Nat.cast_sub hk]; push_cast; ring) z
  simp_rw [h1, h2]
  exact int_prod _ _ _ _
