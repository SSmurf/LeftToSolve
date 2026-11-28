import Mathlib

/-!
# OEIS A284535: a(n)/n -> r for the n-th 1 of the 0-limiting word of 0 -> 1, 1 -> 0101

Source: https://oeis.org/A284535 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code, submitted by @SSmurf.

Entry (Clark Kimberling, Apr 07 2017), offset 1: Positions of 1 in A284533; complement of A284534.
Comment: Conjecture: a(n)/n -> sqrt(3).
A284533 is the 0-limiting word of the morphism 0 -> 1, 1 -> 0101.

Formalization notes:
* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* `iter k` is the k-th iterate of the morphism applied to the word 0:
  0 -> 1 -> 0101 -> 1010110101 -> ...
  The iterates with an even number of steps start with 0 and each extends the previous even one;
  those with an odd number of steps start with 1 and each extends the previous odd one. As in the
  comment of A284533, the 0-limiting word is the limit of the iterates with an even number of
  steps (it starts 0, 1, 0, 1, 1, 0, 1, 0, as the data of A284533).
* `A284533 i` is the i-th letter (i >= 1) of that word, read off `iter (2 * i)`, which has more
  than i letters; any later iterate of the same parity gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with A284533(i) = 1, counted from 1 as in the
  entry: `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = 2, 4, 5, 7, 9, 10, 12, 14, the entry's data.
* `main` states that a(n)/n converges to sqrt(3) in the reals (`Filter.Tendsto` along
  `Filter.atTop`). The term at n = 0 (a division by zero, which is 0 in Lean) plays no role in the
  limit.
* The entry's comment does not give the range of n; `main` takes every n >= 1, the range of the
  sequence (offset 1).
-/

namespace OMA.S_oeis_a284535

/-- The morphism 0 -> 1, 1 -> 0101 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [1]
  | _ => [0, 1, 0, 1]

/-- The k-th iterate of the morphism applied to the word 0. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- A284533(i) for i >= 1: the i-th letter of the 0-limiting word, read off `iter (2 * i)`. -/
def A284533 (i : ℕ) : ℕ := (iter (2 * i)).getD (i - 1) 0

/-- A284535(n) for n >= 1: the position of the n-th 1 in A284533. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A284533 i = 1) (n - 1)

/-- Kimberling's conjecture: a(n)/n tends to r. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds (Real.sqrt 3)) := by
  sorry

end OMA.S_oeis_a284535
