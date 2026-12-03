import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a092506

/-!
# A092506: Prime numbers of the form 2^n + 1

Source: https://oeis.org/A092506
Credit: @niclorusso

Conjecture (Benoit Cloitre, Mar 02 2018, in the comments of A092506): these are the only solutions
to the equation A000010(x)+A000010(x-1)=floor((3x-2)/2).

Conventions:
* A000010 is Euler's totient (`Nat.totient`); floor((3x-2)/2) is the natural-number quotient
  `(3 * x - 2) / 2`.
* x ranges over the positive integers, as in the OEIS (A000010 has offset 1). For x >= 1 both
  x - 1 and 3x - 2 are exact natural-number subtractions; the excluded x = 0 would give 0 = 0 in
  truncated arithmetic, which is not a solution of the original equation.
* "these are the only solutions" is stated as a set equality: the positive solutions x are exactly
  the primes of the form 2^n + 1 (the terms of A092506: 2, 3, 5, 17, 257, 65537, ...).
-/

namespace OMA.S_oeis_a092506

/-- Cloitre's conjecture on A092506: the positive `x` with
`phi(x) + phi(x - 1) = floor((3x - 2)/2)` are exactly the primes of the form `2^n + 1`. -/
theorem main :
    {x : ℕ | 1 ≤ x ∧ Nat.totient x + Nat.totient (x - 1) = (3 * x - 2) / 2} =
      {p : ℕ | p.Prime ∧ ∃ n : ℕ, p = 2 ^ n + 1} := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092506

-- END oeis-a092506

-- BEGIN oeis-a092517

/-!
# A092517: Product of tau values for consecutive integers.

Source: https://oeis.org/A092517
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

a(n) is the maximum number of b > 0, which allows us to write (n+1)^2 as a sum of n+1
parts. Each part is of the form b^c and c is an integer >= 0 independent for each part.
It is conjectured that for all n the number of possible b reaches a(n).
-/

namespace OMA.S_oeis_a092517

def IsValidBase (n b : ℕ) : Prop :=
  0 < b ∧ ∃ f : Fin (n + 1) → ℕ, (∑ i, b ^ f i) = (n + 1) ^ 2

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ({b : ℕ | IsValidBase n b}).ncard =
        (Nat.divisors n).card * (Nat.divisors (n + 1)).card := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092517

-- END oeis-a092517

-- BEGIN oeis-a092634

/-!
# A092634: a(n) = 1 - Sum_{k=2..n} k*k!.

Source: https://oeis.org/A092634
Credit: @marcelopierry

Conjecture (R. J. Mathar, Sep 27 2014, in the formulas of A092634):
a(n) + (-n-3)*a(n-1) + (2*n+1)*a(n-2) + (-n+1)*a(n-3) = 0.

Conventions:
* The sequence has offset 2 (data -3, -21, -117, -717, -5037, ...); it is computed in the
  integers.
* The recurrence involves a(n-3), so it is stated for n >= 5, where all four terms lie in the
  range of the sequence.
-/

namespace OMA.S_oeis_a092634

/-- A092634(n) = 1 - Sum_{k=2..n} k*k!. -/
def a (n : ℕ) : ℤ := 1 - ∑ k ∈ Finset.Icc 2 n, (k : ℤ) * (k.factorial : ℤ)

/-- Mathar's conjectured recurrence. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    a n + (-(n : ℤ) - 3) * a (n - 1) + (2 * (n : ℤ) + 1) * a (n - 2) +
      (-(n : ℤ) + 1) * a (n - 3) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092634

-- END oeis-a092634

-- BEGIN oeis-a092674

/-!
# Constant coefficients in the A092674 polynomial recurrence

The first polynomial is X. Thereafter the construction uses the triangular
number and the original floor weights. The extra index zero contributes
zero and lets Fin n represent the preceding indices. The conjecture
asserts nonnegativity of every constant coefficient.

Source: https://oeis.org/A092674
Credit: @KoaOkano
-/

namespace OMA.S_oeis_a092674

open Polynomial Finset

noncomputable def polynomial : ℕ → ℤ[X]
  | 0 => 0
  | 1 => X
  | n+2 => C (((n+3).choose 2 : ℕ) : ℤ) -
      ∑ i : Fin (n+2), polynomial i.val * C (((n+2)/i.val : ℕ) : ℤ)
termination_by n => n
decreasing_by exact Fin.isLt _

theorem main : ∀ n : ℕ, 0 < n → 0 ≤ (polynomial n).coeff 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092674

-- END oeis-a092674

-- BEGIN oeis-a092905

/-!
# A092905: Triangle, read by rows, such that the partial sums of the n-th row form the n-th diagonal, for n>=0, where each row begins with 1.

Source: https://oeis.org/A092905
Credit: @Mapika (AI-assisted: Claude Code, model claude-opus-5-5).

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## The conjecture

OEIS A092905, offset 0, COMMENTS line (Wolfdieter Lang, Dec 03 2012):

> The triangle with entry a(n,m) = T(n-1,m-1), n >= 1, m = 1, ..., n, is obtained from the
> partition array A103921 when in row n all entries belonging to part number m are summed
> (a conjecture).

with the example

> T(5,3) = a(6,4) = 4 because the partitions of 6 with 4 parts are 1113 and 1122, with the
> number of distinct parts 2 and 2, respectively, summing to 4 (see the array A103921).

A103921 is the irregular triangle whose row `n` lists the numbers of distinct parts of the
partitions of `n` (in Abramowitz-Stegun order, which groups the partitions of `n` by their
number of parts). So the conjecture says: for `n ≥ 1` and `1 ≤ m ≤ n`, the sum, over the
partitions of `n` into exactly `m` parts, of the number of distinct parts equals `T(n-1, m-1)`.

## Modelling choices

* `T` is the triangle A092905 given by its FORMULA line
  `T(n, k) = sum_{j=0..k} T(n-k, j), with T(n, 0) = 1 for all n>=0`, for `0 ≤ k ≤ n`.
  Entries outside the triangle (`k > n`), which occur in that sum when `j > n - k`, are `0`.
  This definition reproduces the DATA line of the entry
  (`1, 1,1, 1,2,1, 1,3,2,1, 1,4,4,2,1, ...`).
* Partitions are Mathlib's `Nat.Partition n` (multisets of positive integers summing to `n`);
  "part number m" means the partition has exactly `m` parts (counted with multiplicity,
  `Multiset.card p.parts = m`, as in the example: 1113 and 1122 have 4 parts), and the number
  of distinct parts is `p.parts.toFinset.card`. The order of the partitions inside a row of
  A103921 plays no role in the sum.
* The identity is stated in `ℕ` on exactly the range of the source: `n ≥ 1`, `1 ≤ m ≤ n`.
-/

namespace OMA.S_oeis_a092905

/-- The triangle A092905: `T n 0 = 1`, `T n k = ∑_{j=0..k} T (n-k) j` for `1 ≤ k ≤ n`,
and `T n k = 0` outside the triangle (`k > n`). -/
def T : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 =>
    if h : k + 1 ≤ n then ∑ j ∈ Finset.range (k + 2), T (n - (k + 1)) j else 0
termination_by n => n
decreasing_by omega

/-- Row `n` of A103921 summed over the partitions with exactly `m` parts: the total number of
distinct parts of the partitions of `n` into exactly `m` parts. -/
def a (n m : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n => Multiset.card p.parts = m),
    p.parts.toFinset.card

/-- Wolfdieter Lang's conjecture (Dec 03 2012): `a(n,m) = T(n-1,m-1)` for `n ≥ 1`,
`m = 1, ..., n`. -/
theorem main : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ≤ n → a n m = T (n - 1) (m - 1) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092905

-- END oeis-a092905
