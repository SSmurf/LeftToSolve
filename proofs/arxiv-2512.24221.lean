import OMAStatements.S_arxiv_2512_24221
import Mathlib

namespace OMA.S_arxiv_2512_24221.Proof
open OMA.S_arxiv_2512_24221

lemma nim (n g : ℕ) : nimCopies n g = if n % 2 = 1 then g else 0 := by
  induction n with
  | zero => simp [nimCopies]
  | succ n ih =>
    rw [nimCopies, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have : (n + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (n + 1) % 2 = 0 := by omega
      simp [h, this]

lemma star (n : ℕ) : starValue (n + 1) = if (n + 1) % 2 = 0 then 2 else 1 := by
  rw [starValue, nim]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have : (n + 1) % 2 = 1 := by omega
    simp [h, this, mex]
  · have : (n + 1) % 2 = 0 := by omega
    simp [h, this, mex]

lemma tree (m : ℕ) (hm : 0 < m) (n : ℕ) :
    treeValue m (n + 1) = if m % 2 = 0 then 1 else if (n + 1) % 2 = 0 then 3 else 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  induction n with
  | zero =>
    rw [treeValue, nim, nim, nim, star]
    simp only [treeValue, Nat.add_sub_cancel]
    rcases Nat.mod_two_eq_zero_or_one m' with h | h
    · have h1 : (m' + 1) % 2 = 1 := by omega
      have h2 : ((0 + 1) * (m' + 1)) % 2 = 1 := by omega
      simp [h, h1, mex]
    · have h1 : (m' + 1) % 2 = 0 := by omega
      have h2 : ((0 + 1) * (m' + 1)) % 2 = 0 := by omega
      simp [h, h1, mex]
  | succ n ih =>
    rw [treeValue, ih, nim, nim, nim, star]
    simp only [Nat.add_sub_cancel]
    rcases Nat.mod_two_eq_zero_or_one m' with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h1 : (m' + 1) % 2 = 1 := by omega
      have h2 : ((n + 1 + 1) * (m' + 1)) % 2 = 0 := by rw [Nat.mul_mod]; simp [h1]; omega
      have h3 : (n + 1) % 2 = 1 := by omega
      have h4 : (n + 1 + 1) % 2 = 0 := by omega
      simp [h, h1, h2, h3, h4, mex]
    · have h1 : (m' + 1) % 2 = 1 := by omega
      have h2 : ((n + 1 + 1) * (m' + 1)) % 2 = 1 := by rw [Nat.mul_mod]; simp [h1]; omega
      have h3 : (n + 1) % 2 = 0 := by omega
      have h4 : (n + 1 + 1) % 2 = 1 := by omega
      simp [h, h1, h2, h3, h4, mex]
    · have h1 : (m' + 1) % 2 = 0 := by omega
      have h2 : ((n + 1 + 1) * (m' + 1)) % 2 = 0 := by rw [Nat.mul_mod]; simp [h1]
      have h3 : (n + 1) % 2 = 1 := by omega
      have h4 : (n + 1 + 1) % 2 = 0 := by omega
      simp [h, h1, h2, h3, mex]
    · have h1 : (m' + 1) % 2 = 0 := by omega
      have h2 : ((n + 1 + 1) * (m' + 1)) % 2 = 0 := by rw [Nat.mul_mod]; simp [h1]
      have h3 : (n + 1) % 2 = 0 := by omega
      have h4 : (n + 1 + 1) % 2 = 1 := by omega
      simp [h, h1, h2, h3, mex]

end OMA.S_arxiv_2512_24221.Proof

open OMA.S_arxiv_2512_24221 OMA.S_arxiv_2512_24221.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24221.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact star k
  · intro n m hn hm
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact tree m hm k
