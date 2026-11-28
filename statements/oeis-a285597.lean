import Mathlib

/-!
# OEIS A285597: a(n)/n -> r for the n-th 0 of the 0-limiting word of 0 -> 11, 1 -> 0111

Source: https://oeis.org/A285597 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code, submitted by @SSmurf.

Entry (Clark Kimberling, May 01 2017), offset 1: Positions of 0 in A285596; complement of A285598.
Comment: Conjecture:  a(n)/n -> (5+sqrt(17))/2.
A285596 is the 0-limiting word of the morphism 0 -> 11, 1 -> 0111.

Formalization notes:
* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* `iter k` is the k-th iterate of the morphism applied to the word 0:
  0 -> 11 -> 01110111 -> 1101110111011111011101110111 -> ...
  The iterates with an even number of steps start with 0 and each extends the previous even one;
  those with an odd number of steps start with 1 and each extends the previous odd one. As in the
  comment of A285596, the 0-limiting word is the limit of the iterates with an even number of
  steps (it starts 0, 1, 1, 1, 0, 1, 1, 1, as the data of A285596).
* `A285596 i` is the i-th letter (i >= 1) of that word, read off `iter (2 * i)`, which has more
  than i letters; any later iterate of the same parity gives the same letter.
* `a n` is the n-th (n >= 1) position i >= 1 with A285596(i) = 0, counted from 1 as in the
  entry: `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = 1, 5, 11, 15, 19, 25, 29, 33, the entry's data.
* `main` states that a(n)/n converges to (5+sqrt(17))/2 in the reals (`Filter.Tendsto` along
  `Filter.atTop`). The term at n = 0 (a division by zero, which is 0 in Lean) plays no role in the
  limit.
* The entry's comment does not give the range of n; `main` takes every n >= 1, the range of the
  sequence (offset 1).
-/

namespace OMA.S_oeis_a285597

/-- The morphism 0 -> 11, 1 -> 0111 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [1, 1]
  | _ => [0, 1, 1, 1]

/-- The k-th iterate of the morphism applied to the word 0. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- A285596(i) for i >= 1: the i-th letter of the 0-limiting word, read off `iter (2 * i)`. -/
def A285596 (i : ℕ) : ℕ := (iter (2 * i)).getD (i - 1) 0

/-- A285597(n) for n >= 1: the position of the n-th 0 in A285596. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A285596 i = 0) (n - 1)

/-- Kimberling's conjecture: a(n)/n tends to r. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds ((5 + Real.sqrt 17) / 2)) := by
  sorry

end OMA.S_oeis_a285597
