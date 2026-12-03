import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a095149

/-!
# Superprimorial divisors in the Bell–Aitken triangle
Source: https://oeis.org/A095149 (Gus Wiseman, August 2020)
Credit: @NOELOO6

Index rows and columns from zero. The initial column is the Bell sequence.
The remaining entries form Aitken’s triangle A011971, written using its
binomial sum of Bell numbers as in the Deutsch formula in A095149.
-/
namespace OMA.S_oeis_a095149
open Finset
noncomputable section

def superprimorial (n : ℕ) := ∏ i : Fin n, Nat.nth Nat.Prime i.val ^ (n-i.val)

def triangle (n : ℕ) : ℕ → ℕ
  | 0 => n.bell
  | k+1 => ∑ i ∈ range (k+1), k.choose i * (n-1-i).bell

theorem main : ∀ n k : ℕ, k≤n →
    Nat.card {d : ℕ // d∣superprimorial n ∧
      (∀ p q : ℕ, p.Prime → q.Prime → 0<d.factorization p →
        d.factorization p=d.factorization q → p=q) ∧
      ∃ m : ℕ, Odd m ∧ d=m*2^k}=triangle n k := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end
end OMA.S_oeis_a095149

-- END oeis-a095149

-- BEGIN oeis-a095338

/-!
# Jovovic's leaf-count formula for OEIS A095338

Source: https://oeis.org/A095338
Source data: https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A095/A095338.seq
Credit: @sntntHb

OEIS A095338 (offset 1) is the total number of leaves in the labeled graphs of order n,
where a leaf is a vertex of degree 1. The first terms are 0, 2, 12, 96, 1280, 30720.

Conjecture (Vladeta Jovovic, Jan 26 2006, quoted from the entry):
a(n) = n*(n-1)*2^binomial(n-1,2).
Status: the entry reports this as correct (Bertran Steinsky): counting the leaves of all
labeled graphs is the same as counting labeled rooted graphs whose root is a leaf. This file
formalizes the statement and does not supply a Lean proof.

Labeled graphs of order n are the simple graphs on the vertex set Fin n.
-/

namespace OMA.S_oeis_a095338

open Classical

/-- The number of leaves (vertices of degree 1) of a simple graph on Fin n. -/
noncomputable def leaves {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun v => G.degree v = 1).card

/-- OEIS A095338: the total number of leaves in the labeled graphs of order n. -/
noncomputable def a (n : ℕ) : ℕ := ∑ G : SimpleGraph (Fin n), leaves G

/-- Jovovic's formula, for every n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = n * (n - 1) * 2 ^ Nat.choose (n - 1) 2 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a095338

-- END oeis-a095338

-- BEGIN oeis-a095380

/-!
# A095380: Number of integers not exceeding 2^n that are impossible as sum-of-divisors of other numbers.

Source: https://oeis.org/A095380
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

Conjecture: ratio of non-sigma numbers tends to one. Increasing majority of numbers
is impossible as a sum of divisors.
-/

namespace OMA.S_oeis_a095380

/-- `m` is in the range of the sum-of-divisors function `σ`. -/
def isSigmaValue (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (∑ d ∈ k.divisors, d) = m

open Classical in
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ n)).filter (fun m => ¬ isSigmaValue m)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 1) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a095380

-- END oeis-a095380

-- BEGIN oeis-a095415

/-!
# A095415: Length of repunits of which the prime factor-digit-excess computed by A095414 equals 0.

Source: https://oeis.org/A095415
Credit: @trnorga

The `n`-th repunit is `R n = 11...1` with `n` ones, i.e. `(10 ^ n - 1) / 9` (A002275).
A095414(`n`) is the excess of the total number of decimal digits of the distinct prime
factors of `R n` over `n`, the number of digits of `R n` itself (`a(1) = -1`; for `n >= 2`
the excess is the sum of the digit lengths of the distinct primes dividing `R n`, minus `n`).

A095415 lists the `n` with excess `0`:

2, 3, 5, 7, 9, 11, 13, 17, 19, 23, 27, 31, 47, 59, 67, 71, 83, 113, 127, 139, 163, 197,
211, 229, 251, 263, 311, 317, 347, 421, 457, 461, ...

Conjecture (Chai Wah Wu, Nov 03 2019), as stated in the entry: except for the prime powers
9 and 27, all terms are prime.

The entry states a second conjecture, not formalised here: except for the number 4, A046413
(the lengths `k` for which the repunit of length `k` has exactly two prime factors) is a
subsequence of A095415.
-/

namespace OMA.S_oeis_a095415

/-- The `n`-th repunit `11...1` with `n` ones: `(10 ^ n - 1) / 9` (A002275). -/
def repunit (n : ℕ) : ℕ := (10 ^ n - 1) / 9

/-- A095414 at `n`: the excess of the total number of decimal digits of the distinct prime
factors of the `n`-th repunit over `n`, the number of digits of that repunit. -/
def digitExcess (n : ℕ) : ℤ :=
  (((repunit n).primeFactors.sum (fun p => (Nat.digits 10 p).length) : ℕ) : ℤ) - (n : ℤ)

/-- `n` is a term of A095415: the prime factor digit excess of the `n`-th repunit is `0`. -/
def IsTerm (n : ℕ) : Prop := digitExcess n = 0

theorem main : ∀ n : ℕ, IsTerm n → n.Prime ∨ n = 9 ∨ n = 27 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a095415

-- END oeis-a095415

-- BEGIN oeis-a095769

/-!
# A095769: a(1)=a(2)=1; a(n)=a(a(a(a(n-1))))+a(n-a(a(a(n-1))))

Source: https://oeis.org/A095769
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A nested (meta-Fibonacci) recurrence generalizing A004001; the sequence (offset 1) starts
1, 1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 9, 9, 10, 11, 11, 12, 13, 13, 14, 15, 16, 17, 17, 17, 18, 19, ...

Conjecture (OEIS formula section): `lim_{n->oo} a(n)/n = 0.682327803828...`, the real positive
root of `x^3 + x = 1`.

Formalization notes:
* The nested recurrence is made explicit by building the list of terms: `table k` is the list
  `[a(1), ..., a(k+2)]`, and each step appends `a(n) = a(t) + a(n - t)` with
  `t = a(a(a(n-1)))`, read from the terms already computed (`term` is the 1-indexed lookup,
  and returns `0` outside the list, which does not occur for this sequence).
* `x^3 + x = 1` has exactly one real root (the left side is strictly increasing), so the limit
  is stated as: some real `c` with `c^3 + c = 1` is the limit of `a(n)/n`.
-/

namespace OMA.S_oeis_a095769

/-- 1-indexed lookup in a list of terms (`0` outside the list). -/
def term (l : List ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else l.getD (i - 1) 0

/-- From `[a(1), ..., a(n-1)]` build `[a(1), ..., a(n)]`. -/
def extend (l : List ℕ) : List ℕ :=
  let n := l.length + 1
  let t := term l (term l (term l (n - 1)))
  l ++ [term l t + term l (n - t)]

/-- `table k = [a(1), ..., a(k+2)]`. -/
def table : ℕ → List ℕ
  | 0 => [1, 1]
  | (k + 1) => extend (table k)

/-- A095769(n), for `n ≥ 1`. -/
def a (n : ℕ) : ℕ :=
  term (table n) n

/-- `a(n)/n` tends to the real root of `x^3 + x = 1`. -/
theorem main :
    ∃ c : ℝ, c ^ 3 + c = 1 ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds c) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a095769

-- END oeis-a095769
