import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a096135

/-!
# A096135: Smallest multiple of n from concatenating a permutation of row n

Source: https://oeis.org/A096135
-- Credit: @julianibarz

Statement:
Triangle read by rows which contains in row n that permutation of the n numbers
T(n-1)+1..T(n) which yields a smallest multiple of n after concatenation.
T(n) are the triangular numbers. If no such multiple exists, the row contains zeros.
Conjecture: No term is zero.

Conventions:
- Offset 1: a(1) is the single entry of row 1; row n (n at least 1) holds
  a(T(n-1)+1), ..., a(T(n)), with T(n) = n(n+1)/2.
- Row n is built from the numbers T(n-1)+1, ..., T(n) (the list rowNums n).
  The concatenation of a list of positive integers is the number whose decimal
  digits are the digits of the entries written one after another (concatNum).
- Among all orderings (List.permutations') of rowNums n whose concatenation is
  divisible by n, row n is one with the smallest concatenation (List.argmin);
  if there is none, row n is n zeros. Ties (two orderings with the same digit
  string) do not affect the conjecture, since every entry of such a row is a
  positive integer.
- a(k) is the k-th entry (1-based) of the rows 1, 2, 3, ... read in order.
- The conjecture says a(k) is nonzero for every k at least 1; equivalently, for
  every n at least 1 some ordering of T(n-1)+1..T(n) concatenates to a multiple of n.
-/

namespace OMA.S_oeis_a096135

/-- The triangular number T(n) = n(n+1)/2. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The n numbers T(n-1)+1, ..., T(n). -/
def rowNums (n : ℕ) : List ℕ := List.range' (tri (n - 1) + 1) n

/-- Decimal concatenation of a list of numbers. -/
def concatNum (l : List ℕ) : ℕ :=
  l.foldl (fun acc x => acc * 10 ^ (Nat.digits 10 x).length + x) 0

/-- Orderings of row n whose concatenation is a multiple of n. -/
def candidates (n : ℕ) : List (List ℕ) :=
  (rowNums n).permutations'.filter (fun l => decide (n ∣ concatNum l))

/-- Row n of the triangle: the ordering with the smallest concatenation that is a
multiple of n, or n zeros if there is no such ordering. -/
def row (n : ℕ) : List ℕ :=
  match (candidates n).argmin concatNum with
  | some l => l
  | none => List.replicate n 0

/-- a(k), k at least 1: the k-th entry of the triangle read by rows. -/
def a (k : ℕ) : ℕ := ((List.range (k + 1)).flatMap row).getD (k - 1) 0

theorem main : ∀ k : ℕ, 1 ≤ k → a k ≠ 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096135

-- END oeis-a096135

-- BEGIN oeis-a096222

/-!
# A096222: Number of different rectangles when a piece of paper is folded n times in alternate directions.

Source: https://oeis.org/A096222 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Mapika (AI-assisted: Claude Code, model claude-opus-5-5).

Entry A096222 (Bill Liebeskind, Jul 29 2004), offset 0. The entry's comment fixes the model:
"In this sequence we count the rectangles in an a X b array of squares, where a=2^floor(n/2)
and b=2^ceiling(n/2)." Formula section, verbatim:
Conjectures from Colin Barker, Feb 04 2020:
G.f.: (1 - 3*x - 9*x^2 + 24*x^3) / ((1 - 2*x)*(1 - 4*x)*(1 - 8*x^2)).
a(n) = 6*a(n-1) - 48*a(n-3) + 64*a(n-4) for n>3.

Formalization notes:
* Folding a sheet n times in alternate directions creates a grid of p X q unit squares with
  p = 2^floor(n/2) and q = 2^ceiling(n/2), as in the entry's comment; ceiling(n/2) is written
  (n + 1) / 2 and floor(n/2) is n / 2 (natural-number division).
* A rectangle of the p X q array of squares (a union of squares forming a rectangle) is
  determined by two distinct horizontal grid lines out of the p + 1 lines and two distinct
  vertical grid lines out of the q + 1 lines; `rectCount p q` counts these choices as pairs of
  2-element subsets. (This reproduces the entry's formula a(n) = a*b*(a+1)*(b+1)/4.)
* The statement is the conjunction of the two conjectures, on the range the entry gives
  (n > 3 for the recurrence). The recurrence is stated in the integers. The generating function
  is A(x) = Sum_{n >= 0} a(n) x^n in the formal power series ring over the rationals, and the
  identity is A = N * D⁻¹, where D has constant term 1.
* Controls from the entry: the definition gives 1, 3, 9, 30, 100, 360, 1296, 4896, 18496 for
  n = 0..8, matching the entry's data.
-/

namespace OMA.S_oeis_a096222

open PowerSeries

/-- The number of rectangles in a `p X q` array of unit squares: a choice of two of the
`p + 1` horizontal grid lines and two of the `q + 1` vertical grid lines. -/
def rectCount (p q : ℕ) : ℕ :=
  ((Finset.range (p + 1)).powersetCard 2 ×ˢ (Finset.range (q + 1)).powersetCard 2).card

/-- A096222(n): rectangles in the `2^floor(n/2) X 2^ceiling(n/2)` array of squares. -/
def a (n : ℕ) : ℕ := rectCount (2 ^ (n / 2)) (2 ^ ((n + 1) / 2))

/-- The generating function Sum_{n >= 0} a(n) x^n. -/
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

/-- Barker's generating function and recurrence for OEIS A096222. -/
theorem main :
    A = (1 - 3 * X - 9 * X ^ 2 + 24 * X ^ 3) * ((1 - 2 * X) * (1 - 4 * X) * (1 - 8 * X ^ 2))⁻¹ ∧
    (∀ n : ℕ, 3 < n → (a n : ℤ) = 6 * a (n - 1) - 48 * a (n - 3) + 64 * a (n - 4)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096222

-- END oeis-a096222

-- BEGIN oeis-a096306

/-!
# Intersection of largest-decimal-digit addition orbits (OEIS A096306)

Source: https://oeis.org/A096306 (Jason Earls). The reference sequence
https://oeis.org/A045844 starts at 1.
Credit: @MMexicann
-/

namespace OMA.S_oeis_a096306

/-- Add the largest decimal digit of the current number. -/
def step (n : ℕ) : ℕ := n + (Nat.digits 10 n).foldl max 0

theorem main : ∀ n : ℕ, 0 < n →
    ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096306

-- END oeis-a096306

-- BEGIN oeis-a096316

/-!
# A096316: an irrational prime-stepped wheel sequence

Source: https://oeis.org/A096316
Credit: @stoyanov-x

Starting from 2 on the decimal wheel, add the successive primes modulo 10.
The displayed sequence omits the initial 2, so its zero-th entry is 4. The
source uses nonrepeating to mean not eventually periodic; this is the standard
interpretation made below. A decimal point is placed before the first term.
-/

namespace OMA.S_oeis_a096316

/-- The displayed term after `n + 1` successive prime moves. -/
noncomputable def term (n : ℕ) : ℕ :=
  (2 + ∑ i ∈ Finset.range (n + 1), Nat.nth Nat.Prime i) % 10

/-- The real number whose decimal expansion is `term 0, term 1, ...`. -/
noncomputable def decimal : ℝ :=
  ∑' n : ℕ, (term n : ℝ) / (10 : ℝ) ^ (n + 1)

theorem main :
    (¬ ∃ p N : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → term (n + p) = term n) ∧
    (¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → term n = 0) ∧
    Irrational decimal := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096316

-- END oeis-a096316

-- BEGIN oeis-a096319

/-!
# OEIS A096319: last digit of sums of primes is not eventually periodic

Source: https://oeis.org/A096319
`a n` is the final decimal digit of the sum of the first `n` primes. Conjecture: this sequence
carried to infinity is non-repeating, i.e. not eventually periodic (so the decimal formed by
concatenating its terms is irrational).

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a096319

/-- Last digit of `∑_{i < n} prime(i+1)`. -/
noncomputable def a (n : ℕ) : ℕ := (∑ i ∈ Finset.range n, Nat.nth Nat.Prime i) % 10

theorem main : ¬ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, a (n + T) = a n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a096319

-- END oeis-a096319
