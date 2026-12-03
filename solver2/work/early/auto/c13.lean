import Mathlib
set_option maxHeartbeats 40000
set_option maxRecDepth 2000

-- BEGIN oeis-a396265


/-!
# A396265: A126706 \ {12, 24} is contained in A396265

Source: https://oeis.org/A396265

Credit: @max-otc

Conjecture: every positive integer that is neither squarefree nor a prime power, other than 12 and 24, is a term of A396265.
Here A396265 is the set of k such that there is r with 0 < r < k, gcd(r,k) > 1, rad(r) not dividing k, and rad(r+m*k) dividing k for some m ≥ 0.
Conventions: rad n is the product of the prime factors of n. r ranges over positive integers, and m over naturals, as in the comment on A396265.
-/

namespace OMA.S_oeis_a396265

/-- The squarefree kernel (radical) of n: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- k is a term of A396265. -/
def InA396265 (k : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ r < k ∧ 1 < Nat.gcd r k ∧ ¬ (rad r ∣ k) ∧
    ∃ m : ℕ, rad (r + m * k) ∣ k

theorem main : ∀ k : ℕ, 0 < k → ¬ Squarefree k → ¬ IsPrimePow k →
    k ≠ 12 → k ≠ 24 → InA396265 k := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a396265

-- END oeis-a396265

-- BEGIN oeis-a396340


/-!
# Infinitely many Fibonacci gaps between consecutive primes

Source: https://oeis.org/A396340 (OEIS Foundation, CC BY-SA 4.0).
Formalization: @sturdy4days.

The conjecture asks for infinitely many consecutive prime pairs whose
difference is a Fibonacci number. The larger primes are strictly ordered.
-/

namespace OMA.S_oeis_a396340

theorem main : ∀ bound : ℕ, ∃ p q : ℕ,
    bound < q ∧ p.Prime ∧ q.Prime ∧ p < q ∧
    (¬ ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q) ∧ (∃ k : ℕ, q - p = Nat.fib k) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a396340

-- END oeis-a396340

-- BEGIN oeis-a396604
.Data.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic

/-!
# A396604: Every positive integer occurs in the binary knight-move spiral

Source: https://oeis.org/A396604 (Scott R. Shannon)
Credit: @Alienchisel

The terms start at 1 and are written in ordinary binary, most significant
bit first, one bit per cell along a square spiral. Each next term is the
least unused positive integer for which occupied 1-cells remain mutually
out of knight's reach, including a provisional 1 in the cell immediately
after its last bit for the leading bit of the next term.
-/

namespace OMA.S_oeis_a396604

/-- The next lattice point on the clockwise square spiral. -/
def nextPosition (x y : ℤ) : ℤ × ℤ :=
  if 0 < x ∧ -x < y ∧ y < x then (x, y - 1)
  else if y < 0 ∧ y < x ∧ x ≤ -y then (x - 1, y)
  else if x < 0 ∧ x ≤ y ∧ y < -x then (x, y + 1)
  else (x + 1, y)

/-- The position of a cell at a zero-based index. -/
def position : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 =>
    let (x, y) := position n
    nextPosition x y

def KnightMove (u v : ℤ × ℤ) : Prop :=
  let dx := (u.1 - v.1).natAbs
  let dy := (u.2 - v.2).natAbs
  (dx = 1 ∧ dy = 2) ∨ (dx = 2 ∧ dy = 1)

/-- The number of bits in the binary expansion of a positive value. -/
def bitLength (v : ℕ) : ℕ := v.log2 + 1

/-- The cell index at which the binary representation of term n starts. -/
def bitOffset (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitOffset a n + bitLength (a n)

/-- Cell i receives a 1 when v is written starting at cell s. -/
def OneAt (s v i : ℕ) : Prop :=
  ∃ k : ℕ, k < bitLength v ∧ i = s + k ∧
    v.testBit (bitLength v - 1 - k) = true

def Eligible (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  let start := bitOffset a n
  let ones : Set ℕ := {i |
    (∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨
      OneAt start v i ∨ i = start + bitLength v}
  0 < v ∧ (∀ j < n, a j ≠ v) ∧
    ∀ i ∈ ones, ∀ j ∈ ones, ¬ KnightMove (position i) (position j)

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
      ∀ v : ℕ, 0 < v → ∃ n : ℕ, a n = v := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a396604

-- END oeis-a396604

-- BEGIN oeis-a396847


/-!
# OEIS A396847: radius of convergence and A(r) = 1

Source: https://oeis.org/A396847
Credit: @max-otc

Claim: let r be the radius of convergence of A(x) = sum a(n) x^n. Then A(r) = 1, and iterating y -> y + y^prime(n) for n = 1, 2, 3, ... starting from y = r tends to 1.
Conventions: offset 1. F 0 = X + X^2 and F (m+1) = F m + (F m)^(prime(m+2)), where the (m+2)-th prime is Nat.nth Nat.Prime (m+1). a k is the coefficient of x^k in F k, which is stable for the infinite composition. The radius r is the sup of the nonnegative x with summable series. A(r) = 1 is stated as HasSum (the series converges at r with sum 1).
Not stated here: the decimal digits of r.
-/

namespace OMA.S_oeis_a396847

/-- Finite stages of the nested composition, as polynomials over ℕ. -/
noncomputable def F : ℕ → Polynomial ℕ
  | 0 => Polynomial.X + Polynomial.X ^ 2
  | (m + 1) => F m + (F m) ^ (Nat.nth Nat.Prime (m + 1))

/-- The sequence a(k) (offset 1): coefficient of x^k in the stabilised composition. -/
noncomputable def a (k : ℕ) : ℕ := (F k).coeff k

/-- Radius of convergence of the series sum a(n) x^n. -/
noncomputable def r : ℝ := sSup {x : ℝ | 0 ≤ x ∧ Summable (fun n => (a n : ℝ) * x ^ n)}

/-- Iteration y_0 = r, y_{n+1} = y_n + y_n^prime(n+1). -/
noncomputable def y : ℕ → ℝ
  | 0 => r
  | (n + 1) => y n + (y n) ^ (Nat.nth Nat.Prime n)

theorem main : HasSum (fun n => (a n : ℝ) * r ^ n) 1 ∧
    Filter.Tendsto y Filter.atTop (nhds 1) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a396847

-- END oeis-a396847

-- BEGIN oeis-a397045


/-!
# OEIS A397045: sums of square roots in [n, n+1)

Source: https://oeis.org/A397045

Credit: @max-otc

Claim: log a(n) ~ k * n^(2/3) for some constant k > 0, where a(n) is the number of distinct real numbers in [n, n+1) that are finite sums of square roots of positive integers (repetitions allowed). Offset is 1; the asymptotic is as n tends to infinity.
Not stated here: the 'possibly k = (81*zeta(3)/Pi^2)^(1/3) = 2.1447...' guess for the value of k.
-/

namespace OMA.S_oeis_a397045

/-- `a n` is the number of distinct reals in `[n, n+1)` that equal a finite sum
(with repetition allowed) of square roots of positive integers. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : ℝ | (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 ∧
    ∃ s : Multiset ℕ, (∀ k ∈ s, 1 ≤ k) ∧ x = (s.map (fun k => Real.sqrt (k : ℝ))).sum}

theorem main : ∃ k : ℝ, 0 < k ∧
    Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3))
      Filter.atTop (nhds k) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a397045

-- END oeis-a397045

-- BEGIN oeis-a397297


/-!
# OEIS A397297: index of n in the EKG-Pascal triangle A397219

Source: https://oeis.org/A397297
Credit: Sudharsan Rajendiran

A397297(n) is the index of `n` in A397219, or -1 if `n` never appears (offset 2). It is
conjectured that every number `>= 2` appears in A397219, i.e. that A397297 never takes the
value -1; this is what we state.

A397219 is the Pascal-like triangle `T(n,k)`, `n >= 0`, `0 <= k <= n`, read by rows (offset 1):
`T(0,0) = 2`; for `n > 0`, `T(n,0)` is the smallest unused number `m` with `gcd(m, T(n-1,0)) > 1`;
for `n > 0` and `1 <= k <= n-1`, `T(n,k)` is the smallest unused `m` with `gcd(m, T(n-1,k-1)) > 1`,
`gcd(m, T(n-1,k)) > 1` and `gcd(m, T(n,k-1)) > 1`; and for `n > 0`, `T(n,n)` is the smallest unused
`m` with `gcd(m, T(n-1,n-1)) > 1` and `gcd(m, T(n,n-1)) > 1`.

Conventions: the triangle is stored flat in reading order: `terms j` is the list of the first
`j + 1` entries (oldest first), and the entry at flat position `j >= 1` lies in row `row j`, the
least `n` with `j < tri (n+1)` where `tri n = n(n+1)/2`, and column `k = j - tri n`. Its neighbors
`T(n-1,k-1)`, `T(n-1,k)`, `T(n,k-1)` are at flat positions `tri (n-1) + k - 1`, `tri (n-1) + k` and
`j - 1`; the three cases above are exactly: the first and third conditions apply when `k >= 1`, the
second when `k < n`. `next` takes the `sInf` of the admissible positive `m` (unused multiples of
the relevant entries' product exist). `A397219 i = (terms (i-1)).getD (i-1) 0` for `i >= 1`.
-/

namespace OMA.S_oeis_a397297

/-- The triangular number `n(n+1)/2`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The row of flat position `j`. -/
noncomputable def row (j : ℕ) : ℕ := sInf {n | j < tri (n + 1)}

/-- The entry at flat position `j` given the earlier entries `L` (oldest first, `L.length = j`). -/
noncomputable def next (j : ℕ) (L : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ L ∧
    (1 ≤ j - tri (row j) → 1 < Nat.gcd m (L.getD (tri (row j - 1) + (j - tri (row j)) - 1) 0)) ∧
    (j - tri (row j) < row j → 1 < Nat.gcd m (L.getD (tri (row j - 1) + (j - tri (row j))) 0)) ∧
    (1 ≤ j - tri (row j) → 1 < Nat.gcd m (L.getD (j - 1) 0))}

/-- `terms j`: the first `j + 1` entries of A397219 in reading order. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | j + 1 => terms j ++ [next (j + 1) (terms j)]

/-- A397219(i) for `i ≥ 1`. -/
noncomputable def A397219 (i : ℕ) : ℕ := (terms (i - 1)).getD (i - 1) 0

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ A397219 i = m := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a397297

-- END oeis-a397297

-- BEGIN oeis-a397501


/-!
# OEIS A397501: set partitions of {0..n} with power-of-2 binomial block sums

Source: https://oeis.org/A397501
Credit: Sudharsan Rajendiran

A397501(n) (offset 0) is the number of set partitions of `{0, ..., n}` in which, for every part `P`,
the sum of `binomial(n, k)` over `k` in `P` is a power of 2. The entry conjectures, for odd `n`,
`a(n) = 2^((n - 1)/2) + 1 + A397551(n)`, where A397551(n) is the number of repeated subset sums
among `binomial(n, 0), ..., binomial(n, floor((n - 1)/2))`, i.e. the number of subset-sum values
that admit at least two distinct representations (as sums over distinct subsets of indices).

Conventions: set partitions of `{0, ..., n}` are `Finpartition (Finset.range (n + 1))`; powers of 2
are `2^e` with `e : ℕ` (so `1` counts). For `n` odd, `floor((n-1)/2) = (n-1)/2` in `ℕ`. The subsets
in A397551 are the subsets of the index set `{0, ..., (n-1)/2}`, the empty subset included (sum 0).
We checked numerically that these definitions reproduce the data of both sequences (A397501 for
`n <= 13` by direct count, A397551 for `n <= 29`) and that the conjecture holds for all odd `n`
in the data (`n <= 47`). The conjecture is stated for every odd `n`.
-/

namespace OMA.S_oeis_a397501

open Classical in
/-- A397501(n): set partitions of `{0, ..., n}` whose parts all have power-of-2 binomial sums. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun P : Finpartition (Finset.range (n + 1)) =>
    ∀ p ∈ P.parts, ∃ e : ℕ, ∑ k ∈ p, Nat.choose n k = 2 ^ e)).card

/-- The subset sums of `binomial(n, i)` over subsets `S` of `{0, ..., (n-1)/2}`. -/
def ssum (n : ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, Nat.choose n i

/-- A397551(n): the number of subset-sum values of `binomial(n, 0), ..., binomial(n, (n-1)/2)`
with at least two distinct representing subsets. -/
def A397551 (n : ℕ) : ℕ :=
  (((Finset.range ((n - 1) / 2 + 1)).powerset.image (ssum n)).filter (fun σ =>
    2 ≤ ((Finset.range ((n - 1) / 2 + 1)).powerset.filter (fun S => ssum n S = σ)).card)).card

theorem main : ∀ n : ℕ, Odd n → a n = 2 ^ ((n - 1) / 2) + 1 + A397551 n := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a397501

-- END oeis-a397501

-- BEGIN oeis-a397699


/-!
# OEIS A397699: every prime appears

Source: https://oeis.org/A397699

Credit: @max-otc

Claim: for A397698(n), insert one decimal digit into n, giving m. Choose the m and prime p that maximize the exponent of p in m, breaking ties by the largest p. A397699(n) is that p. The conjecture is that every prime occurs as some A397699(n), n ≥ 1.
Conventions: offset 1. The inserted digit may go in any position, including after the last digit. The result must have exactly one more digit than n, so a leading zero is not allowed.
Not stated here: Branicky's heuristic that the conjecture is likely true, and his empirical check on primes below 10^4.
-/

namespace OMA.S_oeis_a397699

/-- Numbers obtained by inserting one decimal digit into n (no leading zero in the result). -/
def cand (n : ℕ) : Finset ℕ :=
  (((Finset.range ((Nat.digits 10 n).length + 1)) ×ˢ (Finset.range 10)).image
    (fun x => Nat.ofDigits 10
      ((Nat.digits 10 n).take x.1 ++ [x.2] ++ (Nat.digits 10 n).drop x.1))).filter
    (fun m => (Nat.digits 10 m).length = (Nat.digits 10 n).length + 1)

/-- Every prime p is the associated prime for some n ≥ 1: some m in cand n has p as a prime factor, and the pair (exponent, prime) of p in m is lexicographically maximal over all m' in cand n and primes q dividing m'. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ ∃ m ∈ cand n, p ∈ m.primeFactors ∧
    ∀ m' ∈ cand n, ∀ q ∈ m'.primeFactors,
      m'.factorization q < m.factorization p ∨
      (m'.factorization q = m.factorization p ∧ q ≤ p) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a397699

-- END oeis-a397699

-- BEGIN oeis-a397705
.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A397705: exceptions to ordered Lemoine representations

Source: https://oeis.org/A397705
Conjecture: John W. Nicholson.

For an odd m > 5, test whether m = p + 2*q for primes p and q with p ≤ q.
The source conjectures that the six listed exceptions exhaust the sequence
assuming ordinary Lemoine, which has no order constraint on the two primes.
The index q is bounded by m. If 2*q exceeds m, subtraction gives zero,
which fails the primality test for p.
-/

namespace OMA.S_oeis_a397705

def primePair (m q : ℕ) : Prop := q.Prime ∧ (m - 2 * q).Prime

def Lemoine : Prop :=
  ∀ m : ℕ, 5 < m → m % 2 = 1 → ∃ q ∈ Finset.Icc 2 m, primePair m q

def IsException (m : ℕ) : Prop :=
  5 < m ∧ m % 2 = 1 ∧
    ¬ ∃ q ∈ Finset.Icc 2 m, primePair m q ∧ m - 2 * q ≤ q

theorem main :
    Lemoine → {m : ℕ | IsException m} = ({7, 11, 23, 35, 83, 167} : Set ℕ) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a397705

-- END oeis-a397705

-- BEGIN oeis-a397789


/-!
# A prime-cube exclusion from OEIS A397789

Source: https://oeis.org/A397789 (OEIS Foundation, CC BY-SA 4.0).
Formalization: @sturdy4days.

Use Jianing Song's consecutive-prime formulation from the formula section.
Multiply the lower and upper inequalities by 4 and 2, respectively.
-/

namespace OMA.S_oeis_a397789

theorem main : ∀ p₁ p₂ q : ℕ, p₁.Prime → p₂.Prime → q.Prime → p₁ < p₂ →
    (¬ ∃ p : ℕ, p.Prime ∧ p₁ < p ∧ p < p₂) →
    ¬ ((p₁ + p₂) ^ 2 < 4 * q ^ 3 ∧ 2 * q ^ 3 < p₁ ^ 2 + p₂ ^ 2) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a397789

-- END oeis-a397789

-- BEGIN oeis-a397903


/-!
# Recursive prime sums with two or three summands

Source: https://oeis.org/A397903
Conjecture: Yves Debeuret

The first nine primes end at 23. Beyond those primes, existence
of a representation with two or three distinct summands is equivalent
to the minimum being two or three.
-/

namespace OMA.S_oeis_a397903

inductive RecursivePrime : ℕ → Prop
  | two : RecursivePrime 2
  | three : RecursivePrime 3
  | ofSum {p : ℕ} (s : Finset ℕ) (hp : p.Prime) (hs : 2 ≤ s.card)
      (sum_eq : s.sum id = p) (parts : ∀ q ∈ s, RecursivePrime q) : RecursivePrime p

theorem main : ∀ p : ℕ, p.Prime → 23 < p →
    ∃ s : Finset ℕ, (s.card = 2 ∨ s.card = 3) ∧ s.sum id = p ∧
      ∀ q ∈ s, RecursivePrime q := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a397903

-- END oeis-a397903

-- BEGIN oeis-a398140


/-!
# A398140: Numbers m such that the distinct prime factors of the product m*(m+1)*(m+2)*(m+3) are all consecutive primes beginning with 2 (that is, the product is a term of A055932).

Source: https://oeis.org/A398140
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A398140 (Ken Clements, Jul 21 2026): There are no more
terms in this sequence past 63.

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 4, 5, 7, 63, ...).
* A positive integer N is prime-complete when its distinct prime factors are consecutive primes
  beginning with 2: whenever a prime p divides N, every smaller prime q divides N (helper `PC`).
* The terms are the positive integers m with m*(m+1)*(m+2)*(m+3) prime-complete; the conjecture is
  stated as: every such m is at most 63.
-/

namespace OMA.S_oeis_a398140

/-- The distinct prime factors of N are consecutive primes beginning with 2. -/
def PC (N : ℕ) : Prop := ∀ p q : ℕ, p.Prime → q.Prime → q < p → p ∣ N → q ∣ N

/-- The conjecture recorded in A398140. -/
theorem main : ∀ m : ℕ, 0 < m → PC (m * (m + 1) * (m + 2) * (m + 3)) → m ≤ 63 := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a398140

-- END oeis-a398140

-- BEGIN oeis-a398551


/-!
# A398551: Even numbers that are not sums of two isolated primes.

Source: https://oeis.org/A398551
Credit: @azmiozgen

Conjecture (from the entry): 628 is the last term.

Formalization notes:
* An isolated prime (A007510) is a prime p with neither p - 2 nor p + 2 prime (2 is isolated).
* Stated as: 628 is not a sum of two isolated primes, and every even n > 628 is.
* Controls (computed): among even n < 100000 the last three non-represented are 482, 512, 628.
-/

namespace OMA.S_oeis_a398551

/-- `p` is an isolated prime. -/
def IsIsolated (p : ℕ) : Prop := p.Prime ∧ ¬ (p - 2).Prime ∧ ¬ (p + 2).Prime

/-- The conjecture of the entry. -/
theorem main :
    (¬ ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = 628) ∧
      ∀ n : ℕ, 628 < n → Even n → ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a398551

-- END oeis-a398551

-- BEGIN oeis-a398746


/-!
# Relative halting density for even Antihydra starting values

Source: https://oeis.org/A398746
Conjecture: Christopher Smolen

The proportion uses the first n positive even starting values.
A state becomes none exactly when the process halts.
-/

namespace OMA.S_oeis_a398746

open Filter Function
open scoped Classical Topology

def advance : Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => none
  | some (a, b) =>
    if a % 2 = 0 then some (a + a / 2, b + 2)
    else if b = 0 then none else some (a + a / 2, b - 1)

def Halts (k : ℕ) : Prop :=
  ∃ t : ℕ, advance^[t] (some (k, 0)) = none

noncomputable def proportion (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun k => Halts (2 * (k + 1)))).card : ℝ) / n

theorem main : Tendsto proportion atTop (𝓝 (Real.sqrt 5 - 2)) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a398746

-- END oeis-a398746

-- BEGIN oeis-a399052


/-!
# OEIS A399052: least even c such that prime(n)#/2 + c is prime

Source: https://oeis.org/A399052
Credit: Sudharsan Rajendiran

A399052(n), for `n ≥ 1`, is the least even number `c` such that `prime(n)#/2 + c` is prime, where
`prime(n)#/2` is the product of the odd primes up to `prime(n)` (the data `2, 2, 2, 2, 8, ...` show
that `c` is positive: for `n = 2`, `3 + 0` is prime but `a(2) = 2`). By analogy with Fortune's
conjecture, the entry conjectures that `a(n) < prime(n)^2` for all `n ≥ 1`.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)` (so `prime(1) = 2`), and `prime(n)#` is
Mathlib's `primorial`. Since `a(n)` is the least admissible `c`, the conjecture `a(n) < prime(n)^2`
is equivalent to the existence of an admissible `c < prime(n)^2`; we state it in that form,
alongside the definition of `a`.
-/

namespace OMA.S_oeis_a399052

/-- The `n`-th prime, `n ≥ 1`: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The product of the odd primes up to `prime n`, i.e. `prime(n)# / 2`. -/
noncomputable def oddPrimorial (n : ℕ) : ℕ := primorial (prime n) / 2

/-- `c` is admissible for `n`: a positive even number with `prime(n)#/2 + c` prime. -/
def Admissible (n c : ℕ) : Prop := 0 < c ∧ Even c ∧ (oddPrimorial n + c).Prime

/-- A399052(n): the least admissible `c`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {c | Admissible n c}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ c, Admissible n c ∧ c < prime n ^ 2 := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a399052

-- END oeis-a399052

-- BEGIN oeis-a399145


namespace OMA.S_oeis_a399145
open Finset

/-- On the unit circle, parameter 1 aligns vertices at 1. Parameter 2 places the
two endpoints of a side at angles ±π/r, so its midpoint lies on the positive real axis. -/
noncomputable def root (L : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / L)

def marker (h i : ℕ) := if h=2 then 2*i+1 else i

def nextV (r i : ℕ) := if i+1 < r then i+1 else 0

noncomputable def vertex (h r j : ℕ) : ℂ := (root (h*r))^(marker h j)

noncomputable def side (h r j : ℕ) (p : ℂ) : Prop :=
  p∈openSegment ℝ (vertex h r j) (vertex h r (nextV r j))

def orderPairs (N : ℕ) : Finset (ℕ×ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter (fun t => 3 ≤ t.1 ∧ t.1 < t.2)

def crossingSet (h N : ℕ) : Set ℂ := {p | ∃ m k i j, 3 ≤ m ∧ m < k ∧ k ≤ N ∧
    i < m ∧ j < k ∧ side h m i p ∧ side h k j p}

def noTriple (h : ℕ) : Prop := ∀ m k l i j t, 3 ≤ m → m < k → k < l → i < m → j < k → t < l →
  ∀ p : ℂ, side h m i p → side h k j p → side h l t p → False

/-- Eddie Lin Rui's distinct proper side-crossing and counting conjectures. -/
def Statement : Prop := noTriple 1 ∧ ∀ N : ℕ, 3≤N →
  (crossingSet 1 N).ncard = 2*∑ mk ∈ orderPairs N, (mk.1-mk.1.gcd mk.2)

theorem main : Statement := by (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)
end OMA.S_oeis_a399145

-- END oeis-a399145

-- BEGIN oeis-a399307


/-!
# OEIS A399307: the Lucas–Collatz orbit conjecture away from multiples of five

Source: https://oeis.org/A399307
Lucas representation and iteration: https://oeis.org/A130310 and https://oeis.org/A399721
Credit: @gblacher2
-/

namespace OMA.S_oeis_a399307

/-- The weight at index `i` in the minimal Lucas representation. -/
def lucasWeight : ℕ → ℕ
  | 0 => 2
  | i + 1 => Nat.fib (i + 2) + Nat.fib i

/-- Collect the usable weights from `L₂ = 3` onward in descending order. -/
def descendingWeights (bound : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, _, weights => weights
  | fuel + 1, index, previous, current, weights =>
      if current ≤ bound then
        descendingWeights bound fuel (index + 1) current (previous + current)
          ((index, current) :: weights)
      else weights

/-- Greedy Lucas representation stored as the ascending indices of its set bits. -/
def lucasIndices (n : ℕ) : List ℕ :=
  let weights := descendingWeights n n 2 1 3 []
  let (remainder, indices) := weights.foldl
    (fun (remaining, indices) (index, weight) =>
      if weight ≤ remaining then (remaining - weight, index :: indices)
      else (remaining, indices)) (n, [])
  match remainder with
  | 1 => 1 :: indices
  | 2 => 0 :: indices
  | _ => indices

/-- Remove the final zero only if the shifted indices still give a minimal representation. -/
def step (n : ℕ) : ℕ :=
  let indices := lucasIndices n
  let shifted := indices.map (· - 1)
  let value := (shifted.map lucasWeight).sum
  if 0 ∉ indices ∧ lucasIndices value = shifted then value else 2 * n

def a (index : ℕ) : ℕ := (step^[index]) 23

theorem main : ∀ n : ℕ, 0 < n → ¬ 5 ∣ n →
    ∃ k : ℕ, (∃ j < 132, (step^[k]) n = a j) ∨ (step^[k]) n ∈ ({2, 4, 3, 1} : Finset ℕ) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a399307

-- END oeis-a399307

-- BEGIN oeis-a399325
.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A399325: growth of the odd preimages of 1 under the 7x+1 map

Sources: https://oeis.org/A399325 and https://oeis.org/A267703
Conjecture: Karan Sharma.

Count the odd positive integers up to X that eventually reach 1.
Write the conjectural growth X^(c+o(1)) as convergence of
log(count X) / log(X) to c. The exponent is the root in (0,1) of
1 + 7^(c-1) = 2^c, so the endpoint root 1 is excluded.
-/

namespace OMA.S_oeis_a399325

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 7 * n + 1

def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, step^[k] n = 1

noncomputable def count (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 X).filter fun n => n % 2 = 1 ∧ ReachesOne n).card

theorem main :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      1 + (7 : ℝ) ^ (c - 1) = (2 : ℝ) ^ c ∧
      Filter.Tendsto (fun X : ℕ => Real.log (count X : ℝ) / Real.log (X : ℝ))
        Filter.atTop (nhds c) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a399325

-- END oeis-a399325

-- BEGIN oeis-a399358


/-!
# Infinitely many primes giving prime order for the curve y² = x³ + 7

Source: https://oeis.org/A399358
Conjecture: Sajid Khan Hussain

The filter counts affine points through their representatives
0 through p - 1. The extra point is the point at infinity.
The singular reduction at 7 is excluded, as in the source.
-/

namespace OMA.S_oeis_a399358

def pointCount (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter fun xy =>
    xy.2 ^ 2 % p = (xy.1 ^ 3 + 7) % p).card + 1

theorem main : {p : ℕ | p.Prime ∧ 3 < p ∧ p ≠ 7 ∧ (pointCount p).Prime}.Infinite := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a399358

-- END oeis-a399358

-- BEGIN oeis-a399721
.Data.Nat.Find
import Mathlib.Logic.Function.Iterate

/-!
# OEIS A399721: the four proposed Lucas–Collatz attractors

Sources: https://oeis.org/A399721 and https://oeis.org/A130310
Conjecture: Geoffrey Caveney.

For the canonical representation, repeatedly take the largest eligible
Lucas index. The final remainders 1 and 2 use indices 1 and 0, respectively.
For k ≥ 2, L(k) ≥ 2^(k/2), since L(2) = 3, L(3) = 4, and each two-step
increase at least doubles a Lucas number. This bounds the search for an
index of weight at most m by 2*log2(m)+1. Each subtraction uses a positive
weight, so the initial value is sufficient fuel.

Dropping a trailing zero shifts every occupied index down by one.
Use the resulting value only when its canonical representation is exactly
the shifted representation. Otherwise double, also when the last bit is one.
-/

namespace OMA.S_oeis_a399721

def lucasPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | k + 1 =>
      let (a, b) := lucasPair k
      (b, a + b)

def lucas (k : ℕ) : ℕ := (lucasPair k).1

def greedyIndices : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => [1]
  | _ + 1, 2 => [0]
  | fuel + 1, m + 3 =>
      let k := Nat.findGreatest (fun i => lucas i ≤ m + 3) (2 * (m + 3).log2 + 1)
      k :: greedyIndices fuel (m + 3 - lucas k)

def indices (n : ℕ) : List ℕ := greedyIndices n n

def step (n : ℕ) : ℕ :=
  let digits := indices n
  if 0 ∈ digits then 2 * n
  else
    let shifted := digits.map (fun k => k - 1)
    let value := (shifted.map lucas).sum
    if indices value = shifted then value else 2 * n

theorem main :
    ∀ n : ℕ, 0 < n → ∃ t : ℕ,
      let x := step^[t] n
      if n % 5 = 0 then x = 5 ∨ x = 70 else x = 2 ∨ x = 23 := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a399721

-- END oeis-a399721

-- BEGIN oeis-a400000


/-!
# A400000: The city-building sequence

Source: https://oeis.org/A400000
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture: Let `a(n)` (`n ≥ 0`) be the city-building sequence, where `a(n)` is the least
nonnegative integer `h` such that the point `(n, h)` can see exactly `h` earlier points
`(i, a(i))` (`i < n`) in the natural visibility graph (with collinear points counted as
visible). Then `limsup_{n → ∞} (∑_{k < n} a(k)) / n ≤ 3`.

Conventions:
- For `i < n`, point `(i, a(i))` is visible from `(n, h)` iff no intermediate point
  `(j, a(j))` (`i < j < n`) lies strictly above the line segment from `(i, a(i))` to
  `(n, h)`, i.e., `a(j) * (n - i) ≤ a(i) * (n - j) + h * (j - i)`.
- For a nonnegative sequence `f`, `limsup f ≤ 3` is expressed as
  `∀ ε > 0, ∀ᶠ n in atTop, f n ≤ 3 + ε`.
-/

namespace OMA.S_oeis_a400000

open Filter Classical

/-- Predicate asserting that `a : ℕ → ℕ` is the city-building sequence A400000. -/
def IsCityBuildingSeq (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, IsLeast
    {h : ℕ | ((Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h : ℤ) * ((j : ℤ) - (i : ℤ)))).card = h}
    (a n)

theorem main :
    ∀ a : ℕ → ℕ, IsCityBuildingSeq a →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, ((∑ k ∈ Finset.range n, a k : ℕ) : ℝ) / (n : ℝ) ≤ 3 + ε := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a400000

-- END oeis-a400000

-- BEGIN oeis-a400171
.Data.Nat.Squarefree
import Mathlib.NumberTheory.Primorial

/-!
# A400171 and the primorial-base logarithm

The arithmetic derivative is expanded over the distinct prime factors of k.
The primorial-base logarithm is completely additive and takes a prime p to
the product of the primes strictly below p.

Sources: https://oeis.org/A400171, https://oeis.org/A003415, https://oeis.org/A276085
-/

namespace OMA.S_oeis_a400171

def arithmeticDerivative (k : ℕ) : ℕ :=
  ∑ p ∈ k.primeFactors, k.factorization p * (k / p)

def primorialLog (k : ℕ) : ℕ :=
  ∑ p ∈ k.primeFactors, k.factorization p * primorial (p - 1)

theorem main : ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    (arithmeticDerivative k / primorialLog k = 1 ↔ Squarefree k) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a400171

-- END oeis-a400171

-- BEGIN oeis-a400414


/-!
# A common cycle for the prime iteration

Source: https://oeis.org/A400414
Conjecture: Ya-Ping Lu

Nat.count counts primes strictly below p, so adding one gives the
source's one-based prime index. For an integral prime q, q > p/2
over the rationals is equivalent to q exceeding the natural quotient.
-/

namespace OMA.S_oeis_a400414

open Function
open scoped Classical

noncomputable def advance (p : ℕ) : ℕ :=
  let index := Nat.count Nat.Prime p + 1
  let bound := if Odd index then 2 * p else p / 2
  sInf {q : ℕ | q.Prime ∧ bound < q}

def cycle : Finset ℕ := {11, 23, 47, 97, 197, 397, 199, 101, 53, 29, 17, 37, 19}

theorem main :
    advance^[13] 11 = 11 ∧ (Finset.range 13).image (fun k => advance^[k] 11) = cycle ∧
    ∀ p : ℕ, p.Prime → ∃ k : ℕ, advance^[k] p = 11 := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a400414

-- END oeis-a400414

-- BEGIN oeis-a400474


/-!
# OEIS A400474: maximum number of interior points with pairwise distinct angles that are multiples of pi/n

Source: https://oeis.org/A400474
Credit: @max-otc

Claim: a(n) is the maximum over triangles ABC in the Euclidean plane of the number of points P strictly inside ABC
such that the angles APB, BPC, CPA are pairwise distinct integer multiples of pi/n.
The conjecture is a(n) = (n^2 - 4n + c)/3 with c = 6, -3, 4, 3, 0, -5 for n mod 6 = 0, 1, 2, 3, 4, 5.
Conventions: offset n ≥ 3. Angles are the unoriented angles in [0, pi]. The maximum is taken as sSup in ℕ
(the set of counts is bounded). The formula is stated as 3 * a n = n^2 - 4n + c in ℤ.
-/

namespace OMA.S_oeis_a400474

/-- The plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Number of interior points P of triangle ABC with APB, BPC, CPA pairwise distinct integer multiples of pi/n. -/
noncomputable def cnt (n : ℕ) (A B C : Pt) : ℕ :=
  Set.ncard {P : Pt | P ∈ interior (convexHull ℝ {A, B, C}) ∧
    ∃ i j k : ℕ, EuclideanGeometry.angle A P B = i * Real.pi / n ∧
      EuclideanGeometry.angle B P C = j * Real.pi / n ∧
      EuclideanGeometry.angle C P A = k * Real.pi / n ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k}

/-- a n: maximum of the count over all nondegenerate triangles. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ m = cnt n A B C}

/-- The constant c depending on n mod 6. -/
def c (n : ℕ) : ℤ :=
  match n % 6 with
  | 0 => 6
  | 1 => -3
  | 2 => 4
  | 3 => 3
  | 4 => 0
  | _ => -5

theorem main : ∀ n : ℕ, 3 ≤ n → 3 * (a n : ℤ) = (n : ℤ)^2 - 4 * n + c n := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a400474

-- END oeis-a400474

-- BEGIN oeis-a400582


/-!
# OEIS A400582: rc-simple reverse-complement invariant 2413-avoiding permutations

Source: https://oeis.org/A400582
Credit: Sudharsan Rajendiran

A400582 is the convolution of the number of dissections of a convex `(n+2)`-gon into triangles
and quadrilaterals by nonintersecting diagonals (A001002): `a(0) = 1` and
`a(n) = 2 A001002(n-1) + Sum_{k=0..n-2} A001002(k) A001002(n-2-k)` for `n ≥ 1`.
Eric S. Egge conjectures that `a(n)` is the number of rc-simple permutations of length `2n` which
are invariant under the reverse-complement map and which avoid 2413, where a permutation of
length `2n` invariant under the reverse-complement map is rc-simple whenever it contains no
nontrivial intervals among its first `n` entries.

Conventions: A001002 is given by its closed form
`A001002(n) = (1/(n+1)) Sum_{m=0..n} binomial(n+m, n) binomial(m, n-m)` (Lagrange inversion of
`A = 1 + x A^2 + x^2 A^3`; the division is exact), which reproduces 1, 1, 3, 10, 38, 154, ...
Permutations of length `2n` are `Equiv.Perm (Fin (2n))` acting on positions `0..2n-1`;
reverse-complement invariance is `σ (rev i) = rev (σ i)`. Avoiding 2413 means there are no
positions `p < q < r < s` with `σ r < σ p < σ s < σ q`. A nontrivial interval among the first `n`
entries is a window of consecutive positions `i..j` with `i < j < n` whose values form a set of
consecutive integers (this reading, allowing windows of length 2 to `n`, reproduces the
listed terms 1, 2, 3, 8, 27, 102, 413 by brute force).
-/

namespace OMA.S_oeis_a400582

/-- A001002(n), the number of dissections of a convex `(n+2)`-gon into triangles and
quadrilaterals, by its closed form. -/
def D (n : ℕ) : ℕ :=
  (∑ m ∈ Finset.range (n + 1), Nat.choose (n + m) n * Nat.choose m (n - m)) / (n + 1)

/-- A400582(n). -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else 2 * D (n - 1) + ∑ k ∈ Finset.range (n - 1), D k * D (n - 2 - k)

/-- `σ` is invariant under the reverse-complement map. -/
def RCInvariant {N : ℕ} (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ i : Fin N, σ (Fin.rev i) = Fin.rev (σ i)

/-- `σ` avoids the pattern 2413. -/
def Avoids2413 {N : ℕ} (σ : Equiv.Perm (Fin N)) : Prop :=
  ¬ ∃ p q r s : Fin N, p < q ∧ q < r ∧ r < s ∧ σ r < σ p ∧ σ p < σ s ∧ σ s < σ q

/-- The values of `σ` at the positions `i..j` form a set of consecutive integers. -/
def IsIntervalWindow {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : ℕ) : Prop :=
  ∃ lo : ℕ, ∀ k : Fin N, i ≤ k.val → k.val ≤ j → lo ≤ (σ k).val ∧ (σ k).val ≤ lo + (j - i)

/-- `σ` has no nontrivial interval among its first `n` entries. -/
def RCSimple (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ i j : ℕ, i < j → j < n → ¬ IsIntervalWindow σ i j

open Classical in
theorem main : ∀ n : ℕ,
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) =>
      RCInvariant σ ∧ RCSimple n σ ∧ Avoids2413 σ)).card = a n := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a400582

-- END oeis-a400582

-- BEGIN oeis-a400690
.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A400690: exceeding the initial span with prime gaps at most eight

Source: https://oeis.org/A400690
Sequence: Jwalin Bhatt.

The entry asks whether a later maximal cluster exceeds the initial span
of 111. Index primes from zero. A later cluster has a positive starting
index, with gaps at most eight from its first prime through its last.
The adjacent gaps on both sides must exceed eight.
-/

namespace OMA.S_oeis_a400690

noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

noncomputable def gap (i : ℕ) : ℕ := primeAt (i + 1) - primeAt i

def IsLaterCluster (i j : ℕ) : Prop :=
  0 < i ∧ i ≤ j ∧ 8 < gap (i - 1) ∧
    (∀ k ∈ Finset.Ico i j, gap k ≤ 8) ∧ 8 < gap j

theorem main :
    ∃ i j : ℕ, IsLaterCluster i j ∧ 111 < primeAt j - primeAt i := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a400690

-- END oeis-a400690

-- BEGIN oeis-a400795


/-!
# A400795: infinitude and natural density of strongly nontriangular numbers

Source: https://oeis.org/A400795
T. K. Petersen, J. Validashti and C. Wayland, *Strongly Nontriangular Numbers*.
Formalization: Codex for @dwilfand-sys.
Credit: @dwilfand-sys

The set is the complement in the positive integers of 1 and the values P(i,j)
with both side lengths greater than 1. The density uses the initial segment
from 1 through N inclusive.
-/

namespace OMA.S_oeis_a400795

def triangleCount (i j : ℕ) : ℕ :=
  (i * j + i + j - Nat.gcd i j) / 2

def stronglyNontriangular : Set ℕ :=
  {n | 0 < n ∧ n ≠ 1 ∧
    ¬ ∃ i j : ℕ, 1 < i ∧ 1 < j ∧ triangleCount i j = n}

noncomputable def initialCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n => n ∈ stronglyNontriangular).card

theorem main :
    stronglyNontriangular.Infinite ∧
    Filter.Tendsto (fun N : ℕ => (initialCount N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a400795

-- END oeis-a400795

-- BEGIN oeis-a400984


/-!
# Collatz trajectories of k that contain k + 1 (OEIS A400984)

Source: https://oeis.org/A400984
Credit: @jarrettbranch

A400984 lists the numbers `k > 1` whose trajectory under the Collatz map `T` (A014682:
`T(n) = n/2` for even `n`, `(3n+1)/2` for odd `n`) contains `k + 1`. Its known terms are
`3, 7, 9, 19, 25, 91, 121, 166, 243, 250, 333, 376, 432, 487, 649, 667, 865, 889, 1153, 2307, 3643`.
The comments note that there is no further term below `2.8·10^19`, and that Conjecture 6.1 of
Rozier and Terracol *would imply that the sequence is finite with these 21 terms.*

Conventions:
* The trajectory of `k` is `T^[j] k` for `j ≥ 0`.
* `main` states that the sequence consists exactly of the 21 known terms.
-/

namespace OMA.S_oeis_a400984

/-- The Collatz map A014682. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- A400984 is exactly the 21 known terms. -/
theorem main : {k : ℕ | 1 < k ∧ ∃ j, T^[j] k = k + 1} =
    {3, 7, 9, 19, 25, 91, 121, 166, 243, 250, 333, 376, 432, 487, 649, 667, 865, 889, 1153, 2307,
      3643} := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a400984

-- END oeis-a400984

-- BEGIN oeis-a401119


/-!
# OEIS A401119: power maps on GF(2^n) with differential uniformity 4

Source: https://oeis.org/A401119
Credit: @max-otc

Claim: for even n ≥ 12, a(n) = 2*φ(n/2) + 1 if n ≡ 2 (mod 4); a(n) = 3 if n ≡ 4 (mod 8); a(n) = 1 if n ≡ 0 (mod 8).
Here a(n) is the number of orbits, under d ↦ 2d mod (2^n-1), of exponents d in [1, 2^n-2] with gcd(d, 2^n-1) = 1 such that x ↦ x^d on GF(2^n) has differential uniformity 4.
Differential uniformity is the maximum over a ≠ 0 and b of the number of x with (x+a)^d + x^d = b.
Conventions: offset 3. Orbits are represented as the finset {2^k * d mod (2^n-1) : k < n}, and a(n) counts the distinct such finsets.
-/

namespace OMA.S_oeis_a401119

open Classical

/-- Differential uniformity of x ↦ x^d on GF(2^n). -/
noncomputable def diffUnif (n d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
    m = Set.ncard {x : GaloisField 2 n | (x + a) ^ d + x ^ d = b}}

/-- The orbit of d under multiplication by 2 modulo 2^n - 1. -/
def orbit (n d : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun k => 2 ^ k * d % (2 ^ n - 1))

/-- A401119: number of orbits of admissible exponents with differential uniformity 4. -/
noncomputable def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 (2 ^ n - 2)).filter
    (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n)).card

theorem main : ∀ n : ℕ, 12 ≤ n → Even n →
    (n % 4 = 2 → a n = 2 * Nat.totient (n / 2) + 1) ∧
    (n % 8 = 4 → a n = 3) ∧
    (n % 8 = 0 → a n = 1) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401119

-- END oeis-a401119

-- BEGIN oeis-a401314
.Logic.Function.Iterate

/-!
# OEIS A401314: reaching one in a dynamical system on integers and half-integers

Source: https://oeis.org/A401314
Conjecture: Miquel Cerda.

Store a state x as the natural number y = 2x, as in the OEIS program.
An odd y represents half an odd integer and maps to 6y + 4.
A multiple of four represents an even integer and maps to 3y + 2.
The remaining even y represents an odd integer. Since y is 2 modulo 4,
its successor (y - 2) / 4 is exact. Starting at the integer n and visiting
the integer one therefore means iterating from 2n until reaching 2.
-/

namespace OMA.S_oeis_a401314

def step (y : ℕ) : ℕ :=
  if y % 2 = 1 then 6 * y + 4
  else if y % 4 = 0 then 3 * y + 2
  else (y - 2) / 4

theorem main : ∀ n : ℕ, ∃ k : ℕ, step^[k] (2 * n) = 2 := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401314

-- END oeis-a401314

-- BEGIN oeis-a401365


/-!
# Sun's Conjecture 1.3 for the character mod 4 (OEIS A401365)

Source: https://oeis.org/A401365
Credit: @max-otc

The claim in words: S_{-4}(n) = Sum_{k=1..n} (-1)^(k-Omega(k)) * kronecker(-4,k) is negative for all n >= 1.
Here a(n) = Sum_{k=1..n} lambda(k)*chi_{-4}(k) is A401365 (offset 0, a(0) = 0), and S_{-4}(n) = -a(n) because chi_{-4} vanishes on even k.
The theorem states Sun's claim directly in terms of S_{-4}(n), for all n >= 1.
kronecker(-4,k) is chi_{-4}(k), given by k mod 4 (0 for even k, 1 if k = 1 mod 4, -1 if k = 3 mod 4).
The OEIS comments say this conjecture fails (Gallego 2026, Corollary 4), so the statement is expected to be false. It is stated as the site asks.
-/

namespace OMA.S_oeis_a401365

/-- The nonprincipal Dirichlet character modulo 4, i.e. kronecker(-4,k). -/
def chi (k : ℕ) : ℤ :=
  if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0

/-- Liouville's function lambda(k) = (-1)^Omega(k). -/
def lam (k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (Nat.primeFactorsList k).length

/-- A401365: a(n) = Sum_{k=1..n} lambda(k) * chi_{-4}(k). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, lam k * chi k

/-- Sun's sum S_{-4}(n) = Sum_{k=1..n} (-1)^(k-Omega(k)) * kronecker(-4,k). -/
def S (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - (Nat.primeFactorsList k).length) * chi k

theorem main : ∀ n : ℕ, 1 ≤ n → S n < 0 := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401365

-- END oeis-a401365

-- BEGIN oeis-a401368


/-!
# A401368: even numbers as a twin prime plus a cousin prime

Source: https://oeis.org/A401368

A401368 (offset 1): `a(n)` is the number of ways to write `2n` as `p + q` with `p` a twin prime
and `q` a cousin prime: 0, 0, 1, 1, 2, 1, 3, 3, 3, 4, …  Here a twin prime is a prime `p` with
`p-2` or `p+2` prime (A001097), and a cousin prime is a prime `q` with `q-4` or `q+4` prime
(A023200, A046132). For example `a(15) = 5`:
`30 = 7 + 23 = 11 + 19 = 13 + 17 = 17 + 13 = 19 + 11`.

Conjecture (Ali Ashter, Oct 23 2026): `a(n) > 0` for all `n > 2`, i.e., every even number
greater than 4 is the sum of a twin prime and a cousin prime. The entry notes that this has been
verified for `2n ≤ 3.4*10^10`.

The conjecture is stated in the entry's own i.e. form: existence of a twin prime `p` and a cousin
prime `q` with `p + q = 2n`.

Conventions: everything is in `ℕ`. The truncated subtractions are harmless: `p - 2` is truncated
only for `p < 2`, where `p` is not prime, and for a prime `q < 4` the truncated `q - 4 = 0` is
not prime, just as the negative integer `q - 4` is not a prime.
-/

namespace OMA.S_oeis_a401368

/-- A twin prime (A001097): a prime `p` with `p - 2` or `p + 2` prime. -/
def IsTwinPrime (p : ℕ) : Prop := Nat.Prime p ∧ (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2))

/-- A cousin prime: a prime `q` with `q - 4` or `q + 4` prime. -/
def IsCousinPrime (q : ℕ) : Prop := Nat.Prime q ∧ (Nat.Prime (q - 4) ∨ Nat.Prime (q + 4))

theorem main :
    ∀ n : ℕ, 2 < n → ∃ p q : ℕ, IsTwinPrime p ∧ IsCousinPrime q ∧ p + q = 2 * n := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401368

-- END oeis-a401368

-- BEGIN oeis-a401383


/-!
# Every prime iteration count occurs

Source: https://oeis.org/A401383
Conjecture: Paolo Xausa

An iterate counts only when the quotient is an integer prime.
The first attempted step is included in the termination test.
-/

namespace OMA.S_oeis_a401383

open Function
open scoped Classical

def advance (n : ℕ) : Option ℕ :=
  let u := n ^ 2 + n + 1
  if 3 ∣ u ∧ (u / 3).Prime then some (u / 3) else none

def orbitStep (n : Option ℕ) : Option ℕ :=
  n.bind advance

theorem main : ∀ k : ℕ, ∃ n m : ℕ, orbitStep^[k] (some n) = some m ∧ advance m = none := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401383

-- END oeis-a401383

-- BEGIN oeis-a401476


/-!
# Prime exponents giving primitive practical numbers in OEIS A401476

Frank M. Jackson conjectures that infinitely many primes `p` give a primitive
practical number of the form `2 ^ p - 2`.

A positive integer is practical if every positive integer at most it is a sum of
distinct divisors. As in OEIS A267124, a practical integer is primitive if dividing
it by any prime whose square divides it produces an integer that is no longer
practical. For a squarefree practical number this condition is vacuous.

Source: https://oeis.org/A401476 and https://oeis.org/A267124
(OEIS Foundation, CC BY-SA 4.0).
Formalized by @Qwer2077.
-/

namespace OMA.S_oeis_a401476

def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m ≤ n → ∃ s ⊆ n.divisors, ∑ d ∈ s, d = m

def IsPrimitivePractical (n : ℕ) : Prop :=
  IsPractical n ∧ ∀ q : ℕ, q.Prime → q ^ 2 ∣ n → ¬ IsPractical (n / q)

theorem main : Set.Infinite {p : ℕ | p.Prime ∧ IsPrimitivePractical (2 ^ p - 2)} := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401476

-- END oeis-a401476

-- BEGIN oeis-a401614


/-!
# OEIS A401614: minimal total height of a self-consistent visibility skyline

Source: https://oeis.org/A401614
Credit: Sudharsan Rajendiran

An `n`-building skyline is an `n`-tuple `(h_1, ..., h_n)` of nonnegative integer heights. Building
`i` sees building `j` if every intermediate building `k` (strictly between `i` and `j`) has its
rooftop `(k, h_k)` on or below the straight line joining `(i, h_i)` and `(j, h_j)`. A skyline is
valid if every building `i` sees exactly `h_i` other buildings in total (to its left and right).
A401614(n) is the minimal total height of a valid `n`-building skyline. The OEIS entry conjectures
`a(n+1) ≥ a(n) + 2`. Since `a(0) = a(1) = 0`, the inequality fails at `n = 0`, so we state it for
`n ≥ 1` (the listed first differences are `0, 2, 2, 2, 4, ...`).

Conventions: a skyline is `h : Fin n → ℕ`. For `k` strictly between `i` and `j`, the rooftop
condition is `h_k |j - i| ≤ h_i |j - k| + h_j |k - i|` in `ℤ` (the line condition multiplied by
`|j - i| > 0`). To avoid depending on a convention for `n` with no valid skyline, we state
`a(n+1) ≥ a(n) + 2` in the equivalent form: for `n ≥ 1`, every valid `(n+1)`-building skyline has
total height at least `2` more than that of some valid `n`-building skyline.
-/

namespace OMA.S_oeis_a401614

/-- In the skyline `h`, building `i` sees building `j`: they are distinct and every building
strictly between them has its rooftop on or below the segment joining their rooftops. -/
def Sees {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k : Fin n, (i < k ∧ k < j ∨ j < k ∧ k < i) →
    (h k : ℤ) * |(j : ℤ) - i| ≤ (h i : ℤ) * |(j : ℤ) - k| + (h j : ℤ) * |(k : ℤ) - i|

/-- A skyline is valid if each building of height `h_i` sees exactly `h_i` other buildings. -/
def Valid {n : ℕ} (h : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, Nat.card {j : Fin n // Sees h i j} = h i

/-- A401614(n): the minimal total height of a valid `n`-building skyline. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ h : Fin n → ℕ, Valid h ∧ ∑ i, h i = t}

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ s : Fin (n + 1) → ℕ, Valid s →
      ∃ h : Fin n → ℕ, Valid h ∧ (∑ i, h i) + 2 ≤ ∑ i, s i := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401614

-- END oeis-a401614

-- BEGIN oeis-a401617


/-!
# A401617: Maximum run of equal digits across all bases

Source: https://oeis.org/A401617
Credit: @gblacher2
-/

namespace OMA.S_oeis_a401617

/-- Some base at least two has a block of `k` equal digits in the expansion of `n`.
Reversing the digit order preserves the existence of such a block. -/
def HasRun (n k : ℕ) : Prop :=
  ∃ b d : ℕ, 2 ≤ b ∧ (List.replicate k d).IsInfix (Nat.digits b n)

/-- For every `k ≥ 2`, infinitely many numbers have maximum run length `k`.
A longer run would contain a run of length `k + 1`. -/
theorem main :
    ∀ k : ℕ, 2 ≤ k → {n : ℕ | HasRun n k ∧ ¬ HasRun n (k + 1)}.Infinite := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401617

-- END oeis-a401617

-- BEGIN oeis-a401848


/-!
# A401848: orbits of x -> x^(omega(x)-1) + 1

Source: https://oeis.org/A401848

A401848 (Nguyen Trong Nhan) is the trajectory of 30 under the map
x -> x^(omega(x)-1) + 1, where omega(x) is the number of distinct prime divisors of x.
Its comments state the conjecture: for every integer k >= 2, the orbit starting at k
eventually reaches 2.

Conventions:
* omega(x) is `x.primeFactors.card`; for x >= 2 it is at least 1, so the exponent
  `omega(x) - 1` is never truncated along an orbit starting at k >= 2.
* The orbit of k is `fun m => f^[m] k`; reaching 2 means `f^[m] k = 2` for some m >= 0.
-/

namespace OMA.S_oeis_a401848

/-- The map `x ↦ x ^ (ω(x) - 1) + 1`. -/
def f (x : ℕ) : ℕ := x ^ (x.primeFactors.card - 1) + 1

/-- Every orbit starting at `k ≥ 2` eventually reaches `2`. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∃ m : ℕ, f^[m] k = 2 := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401848

-- END oeis-a401848

-- BEGIN oeis-a401899


/-!
# A401899: distinct Laplacian eigenvalues of a Fibonacci-weighted cycle

Source: https://oeis.org/A401899

Credit: @max-otc

Claim: for 3 ≤ n ≤ 400, a(n) < n exactly at n = 12, 20, 32, 33, 52, 53, 84, 106, 136, 220, 356, with deficits n - a(n) = 3, 5, 8, 1, 13, 1, 21, 1, 34, 55, 89, and a(n) = n elsewhere. Also a(4*F(k)) = 3*F(k) for all k ≥ 4.
Conventions: offset 3. Edge i (i = 1..n) joins vertices i and i+1 mod n and has weight 1 + (term i of A003849), where A003849 has offset 0. In the code, vertices and edges are indexed 0..n-1 and edge j has weight 1 + fibWord j. The eigenvalues are the real roots of det(L - r I).
Not stated here: the vague remark that otherwise a(n) = n except for a sparse set (33, 53, 106, ...) with deficit 1.
-/

namespace OMA.S_oeis_a401899

/-- Finite Fibonacci words: S0 = [0], S1 = [0,1], S(k+2) = S(k+1) ++ S(k). -/
def fibStr : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | (k + 2) => fibStr (k + 1) ++ fibStr k

/-- Term i (offset 0) of the infinite Fibonacci word A003849. -/
def fibWord (i : ℕ) : ℕ := (fibStr (i + 2)).getD i 0

/-- Laplacian of the weighted n-cycle: edge j joins j and j+1 (cyclically), with weight 1 + fibWord j. -/
noncomputable def lap (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin n, ((1 + fibWord j.val : ℕ) : ℝ) •
    Matrix.vecMulVec ((Pi.single j 1 : Fin n → ℝ) - Pi.single (finRotate n j) 1)
      ((Pi.single j 1 : Fin n → ℝ) - Pi.single (finRotate n j) 1)

/-- Number of distinct real eigenvalues of the Laplacian of the weighted n-cycle. -/
noncomputable def a (n : ℕ) : ℕ :=
  {r : ℝ | (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0}.ncard

/-- Pairs (n, deficit) for the exceptional n up to 400. -/
def exc : List (ℕ × ℕ) :=
  [(12, 3), (20, 5), (32, 8), (33, 1), (52, 13), (53, 1), (84, 21), (106, 1),
   (136, 34), (220, 55), (356, 89)]

theorem main :
    (∀ n : ℕ, 3 ≤ n → n ≤ 400 →
      (∀ p ∈ exc, n = p.1 → a n + p.2 = n) ∧ (n ∉ exc.map Prod.fst → a n = n)) ∧
    (∀ k : ℕ, 4 ≤ k → a (4 * Nat.fib k) = 3 * Nat.fib k) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401899

-- END oeis-a401899

-- BEGIN oeis-a401905


/-!
# OEIS A401905: least m such that k/2^n is fusible for every k ≥ m

Source: https://oeis.org/A401905
Credit: Sudharsan Rajendiran

Fusible numbers form the smallest set `F` containing `0` such that `(x + y + 1)/2 ∈ F` whenever
`x, y ∈ F` and `|x - y| < 1`. The entry states that the least fusible number greater than `5/2` is
`5/2 + 2^(-51)` (derived there from `a(52) = 5*2^51 + 2`), which is the value predicted by the Main
Conjecture in Xu's survey on fusible numbers (Table 1). We state this claim.

Conventions: fusible numbers are rational, so we work in `ℚ`; the smallest closed set is encoded
as membership in every set containing `0` and closed under the fuse operation.
-/

namespace OMA.S_oeis_a401905

/-- `x` is fusible: it lies in every set of rationals that contains `0` and contains
`(a + b + 1)/2` whenever it contains `a` and `b` with `|a - b| < 1`. -/
def Fusible (x : ℚ) : Prop :=
  ∀ S : Set ℚ, 0 ∈ S → (∀ a ∈ S, ∀ b ∈ S, |a - b| < 1 → (a + b + 1) / 2 ∈ S) → x ∈ S

/-- The least fusible number greater than `5/2` is `5/2 + 2^(-51)`. -/
theorem main : IsLeast {x : ℚ | Fusible x ∧ 5 / 2 < x} (5 / 2 + 1 / 2 ^ 51) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401905

-- END oeis-a401905

-- BEGIN oeis-a402181


/-!
# A402181 vs A095412 shifted index conjecture

Source: https://oeis.org/A402181
Credit: @max-otc

Claim: a(n) = A095412(n+5) for all n ≥ 2, where a = A402181 and A095412 are both of offset 1.
Conventions: a(n) is the n-th (1-indexed) k with the property, so it is `Nat.nth P (n-1)`. A095412(m) is `Nat.nth Q (m-1)`.
Concatenation of x and y is x * 10^(number of digits of y) + y, with '0' counted as one digit.
Not stated here: the comment about 2^86 being the largest zero-free power of 2.
-/

namespace OMA.S_oeis_a402181

/-- Decimal concatenation of the strings of `x` and `y`, where `0` has length one. -/
def cat (x y : ℕ) : ℕ := x * 10 ^ (max 1 (Nat.digits 10 y).length) + y

/-- k such that concatenating the digit sum and digit product of 2^k, in either order, gives a power of 2. -/
def P (k : ℕ) : Prop :=
  ∃ m : ℕ,
    (cat (Nat.digits 10 (2 ^ k)).sum (Nat.digits 10 (2 ^ k)).prod = 2 ^ m) ∨
    (cat (Nat.digits 10 (2 ^ k)).prod (Nat.digits 10 (2 ^ k)).sum = 2 ^ m)

/-- k such that the digit sum of 2^k is a power of 2 (A095412). -/
def Q (k : ℕ) : Prop := ∃ m : ℕ, (Nat.digits 10 (2 ^ k)).sum = 2 ^ m

theorem main : ∀ n : ℕ, 2 ≤ n → Nat.nth P (n - 1) = Nat.nth Q (n + 4) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a402181

-- END oeis-a402181
