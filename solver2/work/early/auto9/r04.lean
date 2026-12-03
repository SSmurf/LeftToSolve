import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a092920

/-!
# OEIS A092920: Number of strongly monotone partitions of [n]

Source: https://oeis.org/A092920
Credit: Sudharsan Rajendiran

A092920(n) is the number of set partitions of `[n] = {1, ..., n}` that are strongly monotone: the
blocks can be written in increasing order of their least elements and increasing order of their
greatest elements simultaneously. Mikhail Kurkov conjectured (Apr 2023) that
`a(n) = Sum_{k=0..2^(n-1) - 1} b(k)` for `n > 0`, where `b(0) = 1` and
`b(2^m (2n+1)) = Sum_{k=0..[m > 0](m-1)} binomial(m-1, k) b(2^k n)` for `m, n ≥ 0`.

Conventions: `[n]` is `Fin n`, a set partition is a `Finpartition` of `Finset.univ`, and strong
monotonicity is: for any two blocks `B`, `C`, if `min B < min C` then `max B < max C` (blocks are
nonempty, so `Finset.min` and `Finset.max` are genuine elements). The recursion for `b` determines
`b` uniquely (every positive integer is uniquely `2^m (2n+1)`, and `2^k n < 2^m (2n+1)`), so we state
the conjecture for every `b : ℕ → ℕ` satisfying these equations. For `m = 0` the sum has the single
term `k = 0`, with `binomial(-1, 0) = 1`; in `ℕ` this is `Nat.choose (0 - 1) 0 = 1`.
-/

namespace OMA.S_oeis_a092920

/-- A set partition of `Fin n` is strongly monotone if ordering blocks by least element also orders
them by greatest element. -/
def StronglyMonotone {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ B ∈ P.parts, ∀ C ∈ P.parts, B.min < C.min → B.max < C.max

instance {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Decidable (StronglyMonotone P) := by
  unfold StronglyMonotone; infer_instance

/-- A092920(n): the number of strongly monotone set partitions of `[n]`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
    StronglyMonotone P).card

theorem main :
    ∀ b : ℕ → ℕ, b 0 = 1 →
      (∀ m n : ℕ, b (2 ^ m * (2 * n + 1)) =
        ∑ k ∈ Finset.range (if 0 < m then m else 1), (m - 1).choose k * b (2 ^ k * n)) →
      ∀ n : ℕ, 0 < n → a n = ∑ k ∈ Finset.range (2 ^ (n - 1)), b k := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092920

-- END oeis-a092920

-- BEGIN oeis-a092925

/-!
# A092925: a prime one less than a falling product

Source: https://oeis.org/A092925
Credit: @R-Dson

`a(n)` is the smallest prime of the form `n * (n - 1) * ... * (n - k) - 1`, or `0` if no such
prime exists. Conjecture: no term is zero.

Conventions.
- The products are those with `0 ≤ k ≤ n - 2`, so they end with the factor `2`. The data of the
  entry start with `a(3) = 2 = 3 - 1`, `a(4) = 3 = 4 - 1` and `a(5) = 19 = 5 * 4 - 1`, so `k = 0`
  (the product is `n` alone) is included; its example is `a(13) = 13 * 12 * 11 * 10 - 1`.
- `a(n)` is the smallest of those numbers that is prime (not the one with the smallest `k`), and
  it is the infimum in `ℕ` of the set of such primes, so it is `0` exactly when the set is empty.
- The offset of the entry is `3`.
-/

namespace OMA.S_oeis_a092925

/-- `p + 1` is a product `n * (n - 1) * ... * (n - k)` with `0 ≤ k ≤ n - 2`. -/
def IsOfForm (n p : ℕ) : Prop :=
  ∃ k ∈ Finset.range (n - 1), p + 1 = ∏ i ∈ Finset.range (k + 1), (n - i)

/-- Smallest prime of the form `n * (n - 1) * ... * (n - k) - 1`, or `0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ IsOfForm n p}

theorem main : ∀ n : ℕ, 3 ≤ n → 0 < a n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092925

-- END oeis-a092925

-- BEGIN oeis-a092967

/-!
# A092967: Largest prime of the form a squarefree number + 1 where the prime divisors of the
squarefree number are < n.

Source: https://oeis.org/A092967
Credit: @Squee451

Data (offset 1): 2, 3, 7, 7, 31, 31, 211, 211, 211, 211, 2311, 2311, 6007, 6007, 6007, 6007, ...

Conjecture (in the entry's comments; the entry is by Amarnath Murthy, Mar 26 2004): a(n)-1 has
prime(n)-1 divisors.

Conventions.
* The data and the entry's example (a(13) = 6007 = 2*3*7*11*13 + 1) allow the prime divisors to be
  at most n, so `IsCandidate n p` says: `p` is prime, `p - 1` is squarefree, and every prime
  divisor of `p - 1` is at most `n`. `a(n)` is the largest such `p`; the statement is made for
  every `p` that is the largest candidate, without choosing a definition of the maximum.
* prime(n) is the n-th prime, prime(1) = 2: `Nat.nth Nat.Prime (n - 1)`.
* "Has d divisors" counts the positive divisors: `(p - 1).divisors.card`.
* Note: the statement is the conjecture as written, for all n ≥ 1. For n = 4 the candidates are
  2, 3 and 7 (under the strict reading `< n` of the title as well), so a(4) = 7.
-/

namespace OMA.S_oeis_a092967

/-- `p` is a prime of the form (squarefree number with all prime divisors at most `n`) + 1. -/
def IsCandidate (n p : ℕ) : Prop :=
  p.Prime ∧ Squarefree (p - 1) ∧ ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ≤ n

theorem main : ∀ n p : ℕ, 1 ≤ n → IsCandidate n p → (∀ p' : ℕ, IsCandidate n p' → p' ≤ p) →
    (p - 1).divisors.card = Nat.nth Nat.Prime (n - 1) - 1 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092967

-- END oeis-a092967

-- BEGIN oeis-a093210

/-!
# A093210: Row sums of A092964.

Source: https://oeis.org/A093210
Credit: @agchua

Ralf Stephan (Apr 24 2004), in the formula section of A093210:
  Conjecture: a(n) = A060477(n+4) - 2.

A093210 has offset 0. A092964 (offset 0) is the triangle of the numbers > 1 in A051168, with
a(0) = 1: its row n (n >= 0) is A051168(n+4, j) for j = 2..n+2, that is T(n,k) = A051168(n+4, k+2)
for k = 0..n (as in the Mathematica program of A092964, which also gives the first row 1 =
A051168(4, 2)). A051168(h, k) is the number of binary Lyndon words with k ones and h - k zeros;
for h > 0 it equals (1/h) * Sum_{d | gcd(h, k)} mu(d) * binomial(h/d, k/d) (formula of Andrew
Howroyd in A051168), which is `L` below. A060477 (offset 1) is (1/n) * Sum_{d | n} mu(d) *
A000051(n/d) with A000051(m) = 2^m + 1. All values are integers; they are computed in ℚ because
the formulas divide. The conjecture is stated for all n >= 0 (every index n + 4 is at least 4).
-/

namespace OMA.S_oeis_a093210

/-- A051168(h, k) for h > 0: binary Lyndon words with k ones and h - k zeros (Howroyd's formula). -/
noncomputable def L (h k : ℕ) : ℚ :=
  (∑ d ∈ (Nat.gcd h k).divisors,
    (ArithmeticFunction.moebius d : ℚ) * ((Nat.choose (h / d) (k / d) : ℕ) : ℚ)) / h

/-- A092964 as a triangle: T(n, k) = A051168(n + 4, k + 2) for 0 <= k <= n. -/
noncomputable def T (n k : ℕ) : ℚ := L (n + 4) (k + 2)

/-- A093210(n): the sum of row n of A092964. -/
noncomputable def a (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), T n k

/-- A060477(n) = (1/n) * Sum_{d | n} mu(d) * (2^(n/d) + 1). -/
noncomputable def A060477 (n : ℕ) : ℚ :=
  (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) * ((2 : ℚ) ^ (n / d) + 1)) / n

/-- Stephan's conjecture: a(n) = A060477(n+4) - 2 for all n >= 0. -/
theorem main : ∀ n : ℕ, a n = A060477 (n + 4) - 2 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093210

-- END oeis-a093210

-- BEGIN oeis-a093345

/-!
# A093345: a(n) = n! * {1 + Sum[i=1..n, 1/i*Sum(j=0..i-1, 1/j!)]}.

Source: https://oeis.org/A093345
Credit: @agchua

R. J. Mathar (May 30 2014), in the formula section of A093345:
  Conjecture: a(n) -2*n*a(n-1) +(n^2-2)*a(n-2) -(n-2)^2*a(n-3)=0.
The sequence has offset 0 (a(0) = 1). The recurrence uses a(n-3), so the conjecture is stated
for n ≥ 3. The definition is computed in ℚ (its values are integers).
-/

namespace OMA.S_oeis_a093345

/-- A093345(n) = n! * (1 + Sum_{i=1..n} (1/i) * Sum_{j=0..i-1} 1/j!). -/
def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) *
    (1 + ∑ i ∈ Finset.Icc 1 n, (1 / (i : ℚ)) * ∑ j ∈ Finset.range i, 1 / (j.factorial : ℚ))

/-- Mathar's conjecture: for n ≥ 3, a(n) - 2n a(n-1) + (n^2-2) a(n-2) - (n-2)^2 a(n-3) = 0. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    a n - 2 * (n : ℚ) * a (n - 1) + ((n : ℚ) ^ 2 - 2) * a (n - 2)
      - ((n : ℚ) - 2) ^ 2 * a (n - 3) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093345

-- END oeis-a093345
