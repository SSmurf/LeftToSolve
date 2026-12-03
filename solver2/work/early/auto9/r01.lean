import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a092067

/-!
# A092067: a(n) is the smallest number m such that m > 1 and m divides n^m + 1.

Source: https://oeis.org/A092067
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

Conjecture 1: All terms of this sequence are primes. We know if n is odd a(n) is the
smallest prime factor of n+1.
-/

namespace OMA.S_oeis_a092067

noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ m ∣ n ^ m + 1}

theorem main :
    ∀ n : ℕ, 1 ≤ n → Nat.Prime (a n) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092067

-- END oeis-a092067

-- BEGIN oeis-a092089

/-!
# A092089: Number of odd-length palindromes among the k-tuples of partial quotients of the continued fraction expansions of n/r, r = 1, ..., n.

Source: https://oeis.org/A092089
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture: Let n = (2^k0)*(p1^k1)*(p2^k2)*...*(pm^km) be the prime factorization of n
where p1, p2, ..., pm are distinct primes. Then a(n) is multiplicative and is given by
a(n) = f(k0)*g(k1)*g(k2)*...*g(km), where f(0) = 1, f(1) = 2, f(k) = 4(k-1) if k>1 and
g(k) = 2k+1.
-/

namespace OMA.S_oeis_a092089

def euclidCF (a b : ℕ) : List ℕ :=
  if h : b = 0 then []
  else (a / b) :: euclidCF b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

def cfExpansions (n r : ℕ) : List (List ℕ) :=
  let l := euclidCF n r
  match l.reverse with
  | x :: rest => if 1 < x then [l, (1 :: (x - 1) :: rest).reverse] else [l]
  | [] => []

def a (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 1 n,
    ((cfExpansions n r).filter (fun l => l.length % 2 = 1 ∧ l.reverse = l)).length

def f (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 2
  | k => 4 * (k - 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      a n = f (n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (2 * n.factorization p + 1) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092089

-- END oeis-a092089

-- BEGIN oeis-a092119

/-!
# A092119: Euler transform of A001511.

Source: https://oeis.org/A092119
Credit: @xor2k

Gary W. Adamson (Feb 13 2010), in the comment section of A092119:
  Let M = triangle A173238 as an infinite lower triangular matrix. Then A092119 =
  lim_{n->infinity} M^n. Let P(x) = polcoeff A000041 = (1 + x + 2x^2 + 3x^3 + ...), and
  A(x) = polcoeff A092119. Then P(x) = A(x) / A(x^2), an example of a conjectured infinite set
  of operations (cf. A173238).
`main` states both linked claims of this comment as one conjunction: the limit of the powers of
M, and P(x) = A(x)/A(x^2). The closing remark (an example of a conjectured infinite set of
operations, cf. A173238) refers to the general conjectures of A173238 for all shifts k; it is
not part of this row and is not stated (only the case of this row, shift 2, is stated).

Entries used (NAME, offset):
* A092119 (offset 0): Euler transform of A001511.
* A001511 (offset 1): The ruler function: exponent of the highest power of 2 dividing 2n.
  Equivalently, the 2-adic valuation of 2n.
* A000041 (offset 0): a(n) is the number of partitions of n (the partition numbers).
* A173238 (offset 0, read by rows): Triangle by columns, A000041 in every column shifted down
  twice for columns > 0. FORMULA of that entry: T(n,k) = A000041(n-2*k) for k=0..floor(n/2).

Conventions and reading choices (review flags):
* `p n` is the number of partitions of n, `Fintype.card (Nat.Partition n)`.
* `ruler n` is padicValNat 2 (2*n), the 2-adic valuation of 2n (used for n >= 1 only).
* Euler transform. b is the Euler transform of (s(k))_{k>=1} iff
  Sum_{n>=0} b(n) x^n = Product_{k>=1} (1 - x^k)^(-s(k)). `eulerTransform s n` is the
  coefficient of x^n in the finite product over 1 <= k <= n, computed in the formal power series
  ring over ℚ (with the inverse of 1 - x^k there). REVIEW FLAG: the factors with k > n are
  congruent to 1 modulo x^(n+1), so they do not change the coefficient of x^n; the truncation of
  the infinite product at k = n is done by hand.
* `a = eulerTransform ruler` is A092119 (rational valued; its values are the integers of DATA).
* The matrix M. As an infinite lower triangular matrix, M(n,k) = A000041(n-2k) if 2k <= n and
  0 otherwise (this places row n of the triangle A173238 in row n of the matrix, columns
  0..floor(n/2)). Since M is lower triangular, the entries of M^m in rows and columns < d only
  involve the leading d x d block: (M^m)(i,j) = (T_d^m)(i,j) with T_d the d x d truncation.
  REVIEW FLAG: lim_{n->infinity} M^n is read as the entrywise limit of the powers M^m as
  m -> infinity, stated for every truncation size d and every entry (i,j) of T_d^m: the entry is
  eventually constant, equal to A092119(i) in column 0 and to 0 in every column j > 0. So the
  limit matrix has A092119 as its first column and zeros elsewhere (the vector the comments of
  A092119 and A173238 identify with the sequence); both parts of this description are stated.
* P(x) = A(x)/A(x^2) is stated as an identity of formal power series over ℚ, with A(x^2) the
  series with coefficient A092119(n/2) at x^n for even n and 0 for odd n, and with the inverse of
  A(x^2) in ℚ[[x]] (its constant term is A092119(0) = 1, so it is invertible).

Numerical check (Python copy of these definitions, exact integers): A092119 =
1, 1, 3, 4, 10, 13, 26, 35, 66, 88, 150, 202, 331, 442, 688, 919, 1394, 1848, 2716, 3590, ...
(compared with DATA: identical for all 42 terms); A000041: identical with DATA for 43 terms;
A001511: identical with DATA for 42 terms; the triangle M(n,k), 0 <= k <= floor(n/2), read by
rows: identical with the DATA of A173238 for all 72 terms. The 43 x 43 truncation of M raised to
the 10th power has column 0 equal to A092119(0..42) and all other columns 0, and
A092119(n) = Sum_{i <= n/2} A000041(n-2i) A092119(i) holds for n <= 42.
-/

namespace OMA.S_oeis_a092119

/-- A000041: the number of partitions of n. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- A001511 (offset 1): the ruler function, the 2-adic valuation of 2n. -/
def ruler (n : ℕ) : ℕ := padicValNat 2 (2 * n)

/-- The Euler transform of (s(k))_{k>=1}: the coefficient of x^n in
Product_{k>=1} (1 - x^k)^(-s(k)); only the factors with k <= n contribute. -/
noncomputable def eulerTransform (s : ℕ → ℕ) (n : ℕ) : ℚ :=
  PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 n, ((1 - PowerSeries.X ^ k : PowerSeries ℚ)⁻¹) ^ s k)

/-- A092119 (offset 0): the Euler transform of A001511. -/
noncomputable def a (n : ℕ) : ℚ := eulerTransform ruler n

/-- A173238 as an infinite lower triangular matrix: M(n,k) = A000041(n-2k) for 2k <= n. -/
def M (n k : ℕ) : ℕ := if 2 * k ≤ n then p (n - 2 * k) else 0

/-- The leading d x d block of M. -/
def T (d : ℕ) : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => (M i j : ℚ)

/-- Adamson's claims: lim_{m->infinity} M^m has A092119 as column 0 (and zeros elsewhere), and
P(x) = A(x)/A(x^2) with P the partition generating function and A the g.f. of A092119. -/
theorem main :
    (∀ d : ℕ, ∀ i j : Fin d, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        (T d ^ m) i j = if (j : ℕ) = 0 then a i else 0) ∧
    PowerSeries.mk (fun n => (p n : ℚ)) =
      PowerSeries.mk a * (PowerSeries.mk fun n => if 2 ∣ n then a (n / 2) else 0)⁻¹ := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092119

-- END oeis-a092119

-- BEGIN oeis-a092215

/-!
# A092215: Smallest number whose base-2 Reverse and Add! trajectory contains exactly n base-2 palindromes.

Source: https://oeis.org/A092215
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture 2: There is no k > 0 such that the trajectory of k contains more than eleven
base 2 palindromes, i.e., a(n) = -1 for n > 11.
-/

namespace OMA.S_oeis_a092215

def revAdd2 (x : ℕ) : ℕ :=
  x + Nat.ofDigits 2 (Nat.digits 2 x).reverse

def IsPalin2 (x : ℕ) : Prop :=
  (Nat.digits 2 x).reverse = Nat.digits 2 x

theorem main :
    ∀ k : ℕ, 0 < k →
      ∀ s : Finset ℕ, (∀ t ∈ s, IsPalin2 (revAdd2^[t] k)) → s.card ≤ 11 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092215

-- END oeis-a092215

-- BEGIN oeis-a092265

/-!
# A092265: Sum of the smallest parts of distinct partitions

Source: https://oeis.org/A092265 (OEIS Foundation, CC BY-SA 4.0).

George Beck's identity compares this sum with A034296(n) + A237665(n).
A034296 counts the partitions whose distinct part values form a nonempty
interval of positive integers. A237665 counts those with at least two
distinct part values. The identity follows from Shane Chern's work
(https://arxiv.org/abs/1705.10700 and The Mathematics Student 88 (2019), 159–164).

The OEIS indexing starts at n = 1. The sum excludes the empty partition,
so both sides are also zero at n = 0 under these definitions.
-/

namespace OMA.S_oeis_a092265

/-- The least part, with value zero for the empty partition. -/
def smallestPart {n : ℕ} (p : Nat.Partition n) : ℕ :=
  if h : p.parts.toFinset.Nonempty then p.parts.toFinset.min' h else 0

/-- Gap-free partitions, including those with only one distinct part value. -/
def GapFree {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ l r : ℕ, p.parts.toFinset = Finset.Icc l (l + r)

/-- Gap-free partitions with at least two distinct part values. -/
def ConsecutiveDistinctParts {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ l r : ℕ, 1 ≤ r ∧ p.parts.toFinset = Finset.Icc l (l + r)

open Classical in
noncomputable def a034296 (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n => GapFree p)).card

open Classical in
noncomputable def a237665 (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n => ConsecutiveDistinctParts p)).card

/-- The sum of smallest parts in nonempty distinct partitions. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
    (fun p => p.parts.Nodup ∧ p.parts ≠ 0), smallestPart p

theorem main : ∀ n : ℕ, a n = a034296 n + a237665 n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092265

-- END oeis-a092265
