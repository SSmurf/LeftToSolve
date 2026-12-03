import OMAStatements.S_oeis_a160481
import Mathlib

namespace A160481Proof
open OMA.S_oeis_a160481

theorem beta_diag (n : ℕ) : beta n n = 0 := by
  cases n with
  | zero => simp [beta]
  | succ n => simp [beta]

theorem beta_one (k : ℕ) :
    beta (k + 3) 1 = (2 * (k : ℤ) + 3) ^ 2 * beta (k + 2) 1 - ((2 * k + 2).factorial : ℤ) := by
  have : beta (k + 2 + 1) (0 + 1) = (2 * ((k + 2 : ℕ) : ℤ) - 1) ^ 2 * beta (k + 2) 1
      - ((2 * (k + 2) - 2).factorial : ℤ) := by
    rw [beta]; simp
  rw [show 2 * (k + 2) - 2 = 2 * k + 2 by omega] at this
  rw [this]; push_cast; ring

theorem beta_gen (k m : ℕ) (hm : m < k + 1) :
    beta (k + 3) (m + 2) = (2 * (k : ℤ) + 3) ^ 2 * beta (k + 2) (m + 2) - beta (k + 2) (m + 1) := by
  have : beta (k + 2 + 1) (m + 1 + 1) = (2 * ((k + 2 : ℕ) : ℤ) - 1) ^ 2 * beta (k + 2) (m + 1 + 1)
      - beta (k + 2) (m + 1) := by
    rw [beta]
    rw [if_neg (by omega), if_neg (by omega)]
  rw [this]; push_cast; ring

theorem a_eq (n : ℕ) : a (n + 1) = ∑ m ∈ Finset.range n, beta (n + 1) (m + 1) := by
  unfold a
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun m => beta (n + 1) m) 0 n 1]
  rfl

theorem rec (k : ℕ) :
    a (k + 3) = ((2 * (k : ℤ) + 3) ^ 2 - 1) * a (k + 2) - ((2 * k + 2).factorial : ℤ) := by
  have e3 : a (k + 3) = ∑ m ∈ Finset.range (k + 2), beta (k + 3) (m + 1) := a_eq (k + 2)
  have e2 : a (k + 2) = ∑ m ∈ Finset.range (k + 1), beta (k + 2) (m + 1) := a_eq (k + 1)
  have h0 : ∑ m ∈ Finset.range (k + 2), beta (k + 3) (m + 1)
      = ∑ m ∈ Finset.range (k + 1), beta (k + 3) (m + 2) + beta (k + 3) 1 :=
    Finset.sum_range_succ' (fun m => beta (k + 3) (m + 1)) (k + 1)
  have h1 : ∑ m ∈ Finset.range (k + 1), beta (k + 3) (m + 2)
      = ∑ m ∈ Finset.range (k + 1),
        ((2 * (k : ℤ) + 3) ^ 2 * beta (k + 2) (m + 2) - beta (k + 2) (m + 1)) :=
    Finset.sum_congr rfl fun m hm => beta_gen k m (Finset.mem_range.mp hm)
  have h2 : ∑ m ∈ Finset.range (k + 1), beta (k + 2) (m + 2)
      = ∑ m ∈ Finset.range k, beta (k + 2) (m + 2) + beta (k + 2) (k + 2) :=
    Finset.sum_range_succ (fun m => beta (k + 2) (m + 2)) k
  have h3 : ∑ m ∈ Finset.range (k + 1), beta (k + 2) (m + 1)
      = ∑ m ∈ Finset.range k, beta (k + 2) (m + 2) + beta (k + 2) 1 :=
    Finset.sum_range_succ' (fun m => beta (k + 2) (m + 1)) k
  rw [e3, e2, h0, h1, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, h3, beta_diag, beta_one]
  ring

end A160481Proof

open OMA.S_oeis_a160481 A160481Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a160481.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction k with
  | zero => simp [a, beta]
  | succ k ih =>
    rw [show k + 1 + 2 = k + 3 by ring, rec, ih]
    rw [show 2 * (k + 2) - 3 = 2 * k + 1 by omega, show k + 2 - 1 = k + 1 by omega,
      show k + 2 - 2 = k by omega, show 2 * (k + 3) - 3 = 2 * k + 3 by omega,
      show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
    rw [show (2 * k + 3).factorial = (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) by
        rw [Nat.factorial_succ, Nat.factorial_succ],
      show (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1).factorial by rw [Nat.factorial_succ],
      show (k + 2).factorial = (k + 2) * (k + 1).factorial by rw [Nat.factorial_succ],
      show (k + 1).factorial = (k + 1) * k.factorial by rw [Nat.factorial_succ]]
    push_cast
    ring
