import OMAStatements.S_mo_131833
import Mathlib

namespace OMA.Aux131833
open Polynomial

theorem L3 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 3 ℤ = A ^ 2 - (-1) ^ ((3 - 1) / 2) * ((3 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(1 + 2 * X : Polynomial ℤ), (-1 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((3 - 1) / 2)) = -1 := by norm_num
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime ℤ 3, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem L5 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 5 ℤ = A ^ 2 - (-1) ^ ((5 - 1) / 2) * ((5 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(2 + X + 2 * X ^ 2 : Polynomial ℤ), (-X : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((5 - 1) / 2)) = 1 := by norm_num
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime ℤ 5, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem L7 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 7 ℤ = A ^ 2 - (-1) ^ ((7 - 1) / 2) * ((7 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(-2 - X + X ^ 2 + 2 * X ^ 3 : Polynomial ℤ), (-X - X ^ 2 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((7 - 1) / 2)) = -1 := by norm_num
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime ℤ 7, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem L11 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 11 ℤ = A ^ 2 - (-1) ^ ((11 - 1) / 2) * ((11 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(-2 - X + 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 : Polynomial ℤ), (-X - X ^ 4 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((11 - 1) / 2)) = -1 := by norm_num
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime ℤ 11, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem L13 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 13 ℤ = A ^ 2 - (-1) ^ ((13 - 1) / 2) * ((13 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(2 + X + 4 * X ^ 2 - X ^ 3 + 4 * X ^ 4 + X ^ 5 + 2 * X ^ 6 : Polynomial ℤ), (-X - X ^ 3 - X ^ 5 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((13 - 1) / 2)) = 1 := by norm_num
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime ℤ 13, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem L15 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 15 ℤ = A ^ 2 - (-1) ^ ((15 - 1) / 2) * ((15 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(2 - X - 4 * X ^ 2 - X ^ 3 + 2 * X ^ 4 : Polynomial ℤ), (X - X ^ 3 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((15 - 1) / 2)) = -1 := by norm_num
  have h3 : Polynomial.cyclotomic 3 ℤ = (1 + X + X ^ 2 : Polynomial ℤ) := by
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [Polynomial.cyclotomic_prime ℤ 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hne : (1 + X + X ^ 2 : Polynomial ℤ) ≠ 0 := by rw [← h3]; exact Polynomial.cyclotomic_ne_zero 3 ℤ
  have h' : Polynomial.cyclotomic 15 ℤ * (1 + X + X ^ 2 : Polynomial ℤ) = (1 + X ^ 5 + X ^ 10 : Polynomial ℤ) := by
    rw [← h3, show (15 : ℕ) = 3 * 5 from rfl,
      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul (by norm_num) (by norm_num) ℤ, h3]
    simp only [map_add, map_one, map_pow, Polynomial.expand_X]
    ring
  have hc : Polynomial.cyclotomic 15 ℤ = (1 - X + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8 : Polynomial ℤ) := by
    apply mul_right_cancel₀ hne
    rw [h']
    ring
  rw [hc, e]
  push_cast
  ring

theorem L17 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 17 ℤ = A ^ 2 - (-1) ^ ((17 - 1) / 2) * ((17 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(2 + X + 5 * X ^ 2 + 7 * X ^ 3 + 4 * X ^ 4 + 7 * X ^ 5 + 5 * X ^ 6 + X ^ 7 + 2 * X ^ 8 : Polynomial ℤ), (-X - X ^ 2 - X ^ 3 - 2 * X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((17 - 1) / 2)) = 1 := by norm_num
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime ℤ 17, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem L19 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 19 ℤ = A ^ 2 - (-1) ^ ((19 - 1) / 2) * ((19 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(-2 - X + 4 * X ^ 2 - 3 * X ^ 3 - 5 * X ^ 4 + 5 * X ^ 5 + 3 * X ^ 6 - 4 * X ^ 7 + X ^ 8 + 2 * X ^ 9 : Polynomial ℤ), (-X + X ^ 3 - X ^ 4 - X ^ 5 + X ^ 6 - X ^ 8 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((19 - 1) / 2)) = -1 := by norm_num
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime ℤ 19, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem L21 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 21 ℤ = A ^ 2 - (-1) ^ ((21 - 1) / 2) * ((21 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(2 - X + 5 * X ^ 2 - 7 * X ^ 3 + 5 * X ^ 4 - X ^ 5 + 2 * X ^ 6 : Polynomial ℤ), (-X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((21 - 1) / 2)) = 1 := by norm_num
  have h3 : Polynomial.cyclotomic 3 ℤ = (1 + X + X ^ 2 : Polynomial ℤ) := by
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [Polynomial.cyclotomic_prime ℤ 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hne : (1 + X + X ^ 2 : Polynomial ℤ) ≠ 0 := by rw [← h3]; exact Polynomial.cyclotomic_ne_zero 3 ℤ
  have h' : Polynomial.cyclotomic 21 ℤ * (1 + X + X ^ 2 : Polynomial ℤ) = (1 + X ^ 7 + X ^ 14 : Polynomial ℤ) := by
    rw [← h3, show (21 : ℕ) = 3 * 7 from rfl,
      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul (by norm_num) (by norm_num) ℤ, h3]
    simp only [map_add, map_one, map_pow, Polynomial.expand_X]
    ring
  have hc : Polynomial.cyclotomic 21 ℤ = (1 - X + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12 : Polynomial ℤ) := by
    apply mul_right_cancel₀ hne
    rw [h']
    ring
  rw [hc, e]
  push_cast
  ring

theorem L23 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 23 ℤ = A ^ 2 - (-1) ^ ((23 - 1) / 2) * ((23 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(-2 - X + 5 * X ^ 2 + 8 * X ^ 3 + 7 * X ^ 4 + 4 * X ^ 5 - 4 * X ^ 6 - 7 * X ^ 7 - 8 * X ^ 8 - 5 * X ^ 9 + X ^ 10 + 2 * X ^ 11 : Polynomial ℤ), (-X - X ^ 2 + X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 - X ^ 9 - X ^ 10 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((23 - 1) / 2)) = -1 := by norm_num
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime ℤ 23, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem L29 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 29 ℤ = A ^ 2 - (-1) ^ ((29 - 1) / 2) * ((29 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(2 + X + 8 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - 2 * X ^ 5 + 3 * X ^ 6 + 9 * X ^ 7 + 3 * X ^ 8 - 2 * X ^ 9 + X ^ 10 - 3 * X ^ 11 + 8 * X ^ 12 + X ^ 13 + 2 * X ^ 14 : Polynomial ℤ), (-X - X ^ 3 + X ^ 4 - X ^ 6 - X ^ 7 - X ^ 8 + X ^ 10 - X ^ 11 - X ^ 13 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((29 - 1) / 2)) = 1 := by norm_num
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime ℤ 29, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem L31 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 31 ℤ = A ^ 2 - (-1) ^ ((31 - 1) / 2) * ((31 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(-2 - X + 7 * X ^ 2 + 11 * X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 + 3 * X ^ 6 + 5 * X ^ 7 - 5 * X ^ 8 - 3 * X ^ 9 + 8 * X ^ 10 + 2 * X ^ 11 - 11 * X ^ 12 - 7 * X ^ 13 + X ^ 14 + 2 * X ^ 15 : Polynomial ℤ), (-X - X ^ 2 + X ^ 3 + 2 * X ^ 4 - X ^ 6 + X ^ 7 + X ^ 8 - X ^ 9 + 2 * X ^ 11 + X ^ 12 - X ^ 13 - X ^ 14 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((31 - 1) / 2)) = -1 := by norm_num
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  rw [Polynomial.cyclotomic_prime ℤ 31, e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem L33 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 33 ℤ = A ^ 2 - (-1) ^ ((33 - 1) / 2) * ((33 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(2 - X + 8 * X ^ 2 + 5 * X ^ 3 + 2 * X ^ 4 + 14 * X ^ 5 + 2 * X ^ 6 + 5 * X ^ 7 + 8 * X ^ 8 - X ^ 9 + 2 * X ^ 10 : Polynomial ℤ), (-X - X ^ 3 - 2 * X ^ 4 - 2 * X ^ 6 - X ^ 7 - X ^ 9 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((33 - 1) / 2)) = 1 := by norm_num
  have h3 : Polynomial.cyclotomic 3 ℤ = (1 + X + X ^ 2 : Polynomial ℤ) := by
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [Polynomial.cyclotomic_prime ℤ 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hne : (1 + X + X ^ 2 : Polynomial ℤ) ≠ 0 := by rw [← h3]; exact Polynomial.cyclotomic_ne_zero 3 ℤ
  have h' : Polynomial.cyclotomic 33 ℤ * (1 + X + X ^ 2 : Polynomial ℤ) = (1 + X ^ 11 + X ^ 22 : Polynomial ℤ) := by
    rw [← h3, show (33 : ℕ) = 3 * 11 from rfl,
      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul (by norm_num) (by norm_num) ℤ, h3]
    simp only [map_add, map_one, map_pow, Polynomial.expand_X]
    ring
  have hc : Polynomial.cyclotomic 33 ℤ = (1 - X + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 7 + X ^ 9 - X ^ 10 + X ^ 11 - X ^ 13 + X ^ 14 - X ^ 16 + X ^ 17 - X ^ 19 + X ^ 20 : Polynomial ℤ) := by
    apply mul_right_cancel₀ hne
    rw [h']
    ring
  rw [hc, e]
  push_cast
  ring

theorem L35 : ∃ A B : Polynomial ℤ, 4 * Polynomial.cyclotomic 35 ℤ = A ^ 2 - (-1) ^ ((35 - 1) / 2) * ((35 : ℕ) : Polynomial ℤ) * B ^ 2 := by
  refine ⟨(2 - X - 9 * X ^ 2 + 13 * X ^ 3 - 5 * X ^ 4 - 13 * X ^ 5 + 24 * X ^ 6 - 13 * X ^ 7 - 5 * X ^ 8 + 13 * X ^ 9 - 9 * X ^ 10 - X ^ 11 + 2 * X ^ 12 : Polynomial ℤ), (X - X ^ 2 - X ^ 3 + 3 * X ^ 4 - 3 * X ^ 5 + 3 * X ^ 7 - 3 * X ^ 8 + X ^ 9 + X ^ 10 - X ^ 11 : Polynomial ℤ), ?_⟩
  have e : ((-1 : Polynomial ℤ) ^ ((35 - 1) / 2)) = -1 := by norm_num
  have h3 : Polynomial.cyclotomic 5 ℤ = (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : Polynomial ℤ) := by
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [Polynomial.cyclotomic_prime ℤ 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hne : (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : Polynomial ℤ) ≠ 0 := by rw [← h3]; exact Polynomial.cyclotomic_ne_zero 5 ℤ
  have h' : Polynomial.cyclotomic 35 ℤ * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : Polynomial ℤ) = (1 + X ^ 7 + X ^ 14 + X ^ 21 + X ^ 28 : Polynomial ℤ) := by
    rw [← h3, show (35 : ℕ) = 5 * 7 from rfl,
      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul (by norm_num) (by norm_num) ℤ, h3]
    simp only [map_add, map_one, map_pow, Polynomial.expand_X]
    ring
  have hc : Polynomial.cyclotomic 35 ℤ = (1 - X + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13 + X ^ 14 - X ^ 16 + X ^ 17 - X ^ 18 + X ^ 19 - X ^ 23 + X ^ 24 : Polynomial ℤ) := by
    apply mul_right_cancel₀ hne
    rw [h']
    ring
  rw [hc, e]
  push_cast
  ring

theorem nsq9 : ¬ Squarefree 9 := fun h => absurd (Nat.isUnit_iff.1 (h 3 ⟨1, by norm_num⟩)) (by norm_num)
theorem nsq25 : ¬ Squarefree 25 := fun h => absurd (Nat.isUnit_iff.1 (h 5 ⟨1, by norm_num⟩)) (by norm_num)
theorem nsq27 : ¬ Squarefree 27 := fun h => absurd (Nat.isUnit_iff.1 (h 3 ⟨3, by norm_num⟩)) (by norm_num)

end OMA.Aux131833

open OMA.Aux131833 in
theorem OMA.solution : type_of% @OMA.S_mo_131833.main := by
  intro n hn hodd hsq
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n
  all_goals first | (exfalso; revert hodd; decide) | exact absurd hsq nsq9 | exact absurd hsq nsq25 | exact absurd hsq nsq27 | exact L3 | exact L5 | exact L7 | exact L11 | exact L13 | exact L15 | exact L17 | exact L19 | exact L21 | exact L23 | exact L29 | exact L31 | exact L33 | exact L35
