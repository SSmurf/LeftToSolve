import OMAStatements.S_mo_103196
import Mathlib

namespace OMA.S_mo_103196.Proof
open Polynomial

lemma four (a b c : ℕ) : weight (X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ≤ 4 := by
  have hsub : (X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]).support ⊆ {a, b, c, 0} := by
    intro k hk
    rw [mem_support_iff] at hk
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    apply hk
    simp [coeff_X_pow, coeff_one, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
  exact (Finset.card_le_card hsub).trans Finset.card_le_four

lemma fmul (N : ℕ) : f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  rw [f]
  linear_combination (X ^ 3 + X ^ 2 + X) * h2

lemma gmul (N : ℕ) : g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  rw [g]
  linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X) * h2

lemma wf (N : ℕ) (hN : 6 ≤ N) : 5 ≤ weight (f N) := by
  have h0 : (0 : ℕ) ≠ N := by omega
  have h1 : (1 : ℕ) ≠ N := by omega
  have h2 : (2 : ℕ) ≠ N := by omega
  have h3 : (3 : ℕ) ≠ N := by omega
  have hc : ({0, 1, 2, 3, N} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h0]), Finset.card_insert_of_notMem (by simp [h1]),
      Finset.card_insert_of_notMem (by simp [h2]), Finset.card_insert_of_notMem (by simp [h3]),
      Finset.card_singleton]
  rw [← hc]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rw [mem_support_iff, f]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp [coeff_X_pow, coeff_X, coeff_one, h0, h1, h2, h3, h0.symm, h2.symm, h3.symm]

lemma wg (N : ℕ) (hN : 6 ≤ N) : 6 ≤ weight (g N) := by
  have h0 : (0 : ℕ) ≠ N := by omega
  have h1 : (1 : ℕ) ≠ N := by omega
  have h2 : (2 : ℕ) ≠ N := by omega
  have h3 : (3 : ℕ) ≠ N := by omega
  have h4 : (4 : ℕ) ≠ N := by omega
  have hc : ({0, 1, 2, 3, 4, N} : Finset ℕ).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [h0]), Finset.card_insert_of_notMem (by simp [h1]),
      Finset.card_insert_of_notMem (by simp [h2]), Finset.card_insert_of_notMem (by simp [h3]),
      Finset.card_insert_of_notMem (by simp [h4]), Finset.card_singleton]
  rw [← hc]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rw [mem_support_iff, g]
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [coeff_X_pow, coeff_X, coeff_one, h0, h1, h2, h3, h4, h0.symm, h2.symm, h3.symm,
      h4.symm]

end OMA.S_mo_103196.Proof

open OMA.S_mo_103196 OMA.S_mo_103196.Proof Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  refine ⟨X_add_C_ne_zero (1 : ZMod 2) |> fun h => by simpa using h, ?_⟩
  rw [fmul, gmul]
  have a1 := four (N + 1) N 4
  have a2 := four (N + 1) N 5
  have a3 := wf N hN
  have a4 := wg N hN
  omega
