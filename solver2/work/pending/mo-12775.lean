import OMAStatements.S_mo_12775
import Mathlib

namespace OMA.Aux12775

lemma three {V : Type} [DecidableEq V] (a b c : V) (h : ({a, b, c} : Finset V).card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hle : ({a, a, c} : Finset V).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (by simp)]
      exact Finset.card_le_two
    omega
  · rintro rfl
    have hle : ({a, b, a} : Finset V).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (by simp)]
      exact Finset.card_le_two
    omega
  · rintro rfl
    have hle : ({a, b, b} : Finset V).card ≤ 2 := by
      rw [Finset.pair_eq_singleton]
      exact Finset.card_le_two
    omega

end OMA.Aux12775

open OMA.S_mo_12775 OMA.Aux12775 in
theorem OMA.solution : type_of% @OMA.S_mo_12775.main := by
  intro V _ H hH
  constructor
  · rintro ⟨i, j, k, ⟨l, h1, h2, h3⟩, h4⟩
    obtain ⟨hij, hik, hjk⟩ := three i j k (hH _ h4)
    obtain ⟨-, hil, hjl⟩ := three i j l (hH _ h1)
    obtain ⟨-, -, hlk⟩ := three j l k (hH _ h2)
    refine ⟨i, j, k, l, hij, hik, hil, hjk, hjl, Ne.symm hlk, h4, h1, ?_, ?_⟩
    · have e : ({i, k, l} : Finset V) = {l, k, i} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      unfold Adj
      rw [e]
      exact h3
    · have e : ({j, k, l} : Finset V) = {j, l, k} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      unfold Adj
      rw [e]
      exact h2
  · rintro ⟨a, b, c, d, -, -, -, -, -, -, h1, h2, h3, h4⟩
    refine ⟨a, b, c, ⟨d, h2, ?_, ?_⟩, h1⟩
    · have e : ({b, d, c} : Finset V) = {b, c, d} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      unfold Adj
      rw [e]
      exact h4
    · have e : ({d, c, a} : Finset V) = {a, c, d} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      unfold Adj
      rw [e]
      exact h3
