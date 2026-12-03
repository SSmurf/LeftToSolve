import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a093652

/-!
# A093652: identifying its denominator sequence with A082630
Sources: https://oeis.org/A093652 and https://oeis.org/A082630
Credit: @rgoldman73-dev (Codex).

The conjecture is b(n) = A082630(n) for every n >= 1. The auxiliary
sequence b has initial values 1, 2, 5, 8 and recurrence
b(n) = 4*b(n-2) - b(n-4) for n >= 5.

A082630 is specified by Zhuorui He's published sequential algorithm
(July 16, 2025), which starts at (X,Y)=(1,1), emits X, repeatedly
replaces Y by X+Y while 7*(X+Y) <= 11*X, and then replaces X by X+Y.
The inner loop runs at most once for positive X,Y: after one update,
7*(X+(X+Y)) > 11*X. Thus the conditional below implements that loop.
All reachable coordinates are positive. Neither definition uses the
conjectured recurrence for A082630.

This formulation uses the published sequential algorithm as the
specification of A082630. Its equivalence to the original simultaneous
finite-row insertion limit is not formalized here. Integer values retain
ordinary subtraction in the recurrence; both definitions use index n-1
because the source starts at n=1.
-/

namespace OMA.S_oeis_a093652

def step (p : ℤ × ℤ) : ℤ × ℤ :=
  if 7 * (p.1 + p.2) ≤ 11 * p.1 then
    (2 * p.1 + p.2, p.1 + p.2)
  else (p.1 + p.2, p.2)

def state : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => step (state n)

def bZero : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | n + 4 => 4 * bZero (n + 2) - bZero n

def b (n : ℕ) : ℤ := bZero (n - 1)

def a082630 (n : ℕ) : ℤ := (state (n - 1)).1

theorem main : ∀ n : ℕ, 1 ≤ n → b n = a082630 n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093652

-- END oeis-a093652

-- BEGIN oeis-a093681

/-!
# A093681: Sequence contains no 3-term arithmetic progression, starting with 1, 28.

Source: https://oeis.org/A093681
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

a(n) = (Sum_{k=1..n-1} (3^A007814(k) + 1)/2) + f(n), with f(n) a 16-periodic function
with values {1, 27, 26, 27, 23, 27, 26, 27, 14, 28, 28, 28, 28, 28, 28, 28, ...},
n >= 1 (conjectured and checked up to n=1000).
-/

namespace OMA.S_oeis_a093681

/-- Prefix list of length `n` of the lexicographically earliest strictly increasing
sequence starting with `1, 28` and containing no 3-term arithmetic progression. -/
noncomputable def prefixList : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 28]
  | n + 3 =>
    let prev := prefixList (n + 2)
    let last := prev.getLastD 0
    let nxt := sInf {m : ℕ | last < m ∧ ∀ x ∈ prev, ∀ y ∈ prev, x < y → 2 * y ≠ x + m}
    prev ++ [nxt]

/-- The `n`-th term of A093681 (1-indexed). -/
noncomputable def a (n : ℕ) : ℕ :=
  (prefixList n).getLastD 0

/-- The 16-periodic function `f(n)` (1-indexed). -/
def f (n : ℕ) : ℕ :=
  match (n - 1) % 16 with
  | 0 => 1
  | 1 => 27
  | 2 => 26
  | 3 => 27
  | 4 => 23
  | 5 => 27
  | 6 => 26
  | 7 => 27
  | 8 => 14
  | _ => 28

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      a n = (∑ k ∈ Finset.Icc 1 (n - 1), (3 ^ (k.factorization 2) + 1) / 2) + f n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093681

-- END oeis-a093681

-- BEGIN oeis-a093726

/-!
# A093726: Given the infinite continued fraction (1+i)+1/((1+i)+1/((1+i)+...)), where i is the square root of (-1), this is the numerator of the imaginary part of the convergents.

Source: https://oeis.org/A093726
Credit: @agchua

Zhuorui He (Jun 16 2026), in the formula section of A093726:
  Conjecture: a(n)/A093727(n) = A317974(n+1)/A138573(n).

The n-th convergent (n >= 1) of the continued fraction is the value with n partial quotients
1+i, so c(1) = 1+i and c(n+1) = (1+i) + 1/c(n) (examples in the entry: c(2) = (3+i)/2,
c(3) = (8+4i)/5, c(4) = (6+3i)/4, c(5) = (23+11i)/15). Below this is `conv n`, a complex number;
the value `conv 0` is not used. The entry's program takes a(n) as the imaginary part of the
numerator of c(n), and A093727(n) is the denominator of c(n); so c(n) = (A093725(n) +
a(n)*i)/A093727(n) with integers and A093727(n) > 0, and a(n)/A093727(n) is the imaginary part
of c(n). The theorem states the conjecture for every such representation c(n) = (x + y*i)/d with
integers x, y and a positive integer d (y/d is the same for all of them).

A317974 (offset 0): a(n) = 2*(a(n-1)+a(n-2)+a(n-3))-a(n-4) for n >= 4, with initial terms 0,0,1,1.
A138573 (offset 0): a(n) = 2*a(n-1) + 2*a(n-2) + 2*a(n-3) - a(n-4); a(0)=0, a(1)=1, a(2)=2, a(3)=5.
A093726 and A093727 have offset 1, so the claim is for n >= 1.
-/

namespace OMA.S_oeis_a093726

/-- The convergents: conv 1 = 1 + i and conv (n+1) = (1 + i) + 1/conv n; conv 0 is unused. -/
noncomputable def conv : ℕ → ℂ
  | 0 => 0
  | 1 => 1 + Complex.I
  | (n + 2) => (1 + Complex.I) + 1 / conv (n + 1)

/-- A317974: 0, 0, 1, 1, and a(n) = 2*(a(n-1)+a(n-2)+a(n-3))-a(n-4) for n >= 4. -/
def A317974 : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | (n + 4) => 2 * (A317974 (n + 3) + A317974 (n + 2) + A317974 (n + 1)) - A317974 n

/-- A138573: 0, 1, 2, 5, and a(n) = 2*a(n-1) + 2*a(n-2) + 2*a(n-3) - a(n-4) for n >= 4. -/
def A138573 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | (n + 4) => 2 * A138573 (n + 3) + 2 * A138573 (n + 2) + 2 * A138573 (n + 1) - A138573 n

/-- He's conjecture: if c(n) = (x + y*i)/d with d > 0, then y/d = A317974(n+1)/A138573(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ (x y : ℤ) (d : ℕ), 0 < d →
    conv n = ((x : ℂ) + (y : ℂ) * Complex.I) / (d : ℂ) →
    (y : ℝ) / (d : ℝ) = (A317974 (n + 1) : ℝ) / (A138573 n : ℝ) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093726

-- END oeis-a093726

-- BEGIN oeis-a093963

/-!
# A093963: antidiagonal sums of the array A093966, Mathar's recurrence

Title (OEIS): "Antidiagonal sums of array in A093966."
Source: https://oeis.org/A093963

Conjecture quoted from the entry (R. J. Mathar, Nov 10 2013):
"Conjecture: 2*a(n) -5*a(n-1) -(n+2)*a(n-2) +2*(n+6)*a(n-3) +(n-13)*a(n-4)
 -4*(n-3)*a(n-5) +2*(n-3)*a(n-6) = 0."

Definitions and conventions.
* A093966 is the array "number of n-long k-ary words that simultaneously avoid the
  patterns 112 and 221". Here it is taken through the closed formula stated in the
  FORMULA section of A093966 and used by the programs of A093963 (G. C. Greubel,
  Dec 29 2021); in the argument order of the SageMath program,
  `A(n,k) = 1 if n == 1; n if k == 1;
     k!*binomial(n,k) + sum(j*j!*binomial(n,j) for j in 1..k-1) if 2 <= k < n+1;
     sum(j*j!*binomial(n,j) for j in 1..n) otherwise`,
  so `A n k` below is that formula, not a count of words.
* `a n = Sum_{k=1..n} A[k, n-k+1]`, offset 1 as in the OEIS; `a 0 = 0` (empty sum) is
  never used.
* The recurrence involves a(n-6), so it is stated for n >= 7, where every index is at
  least 1. It is an identity between integers, hence the casts to `ℤ`; the subtractions
  `n - i` in the indices are exact because n >= 7.
* Checked against the OEIS data: `a 1, ..., a 27` evaluate to
  1, 3, 8, 20, 49, 123, 312, 824, 2221, 6235, 17904, 53348, 162545, 511747, 1645776,
  5448600, 18404189, ..., 10973746015456, all 27 terms of the DATA section.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a093963

/-- The array of A093966 (argument order of the programs in A093963), by its closed formula. -/
def A (n k : ℕ) : ℕ :=
  if n = 1 then 1
  else if k = 1 then n
  else if 2 ≤ k ∧ k < n + 1 then
    k.factorial * n.choose k + ∑ j ∈ Finset.Icc 1 (k - 1), j * j.factorial * n.choose j
  else ∑ j ∈ Finset.Icc 1 n, j * j.factorial * n.choose j

/-- A093963, offset 1: the antidiagonal sums `Sum_{k=1..n} A[k, n-k+1]`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, A k (n - k + 1)

theorem main : ∀ n : ℕ, 7 ≤ n →
    2 * (a n : ℤ) - 5 * (a (n - 1) : ℤ) - ((n : ℤ) + 2) * (a (n - 2) : ℤ)
      + 2 * ((n : ℤ) + 6) * (a (n - 3) : ℤ) + ((n : ℤ) - 13) * (a (n - 4) : ℤ)
      - 4 * ((n : ℤ) - 3) * (a (n - 5) : ℤ) + 2 * ((n : ℤ) - 3) * (a (n - 6) : ℤ) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093963

-- END oeis-a093963

-- BEGIN oeis-a093964

namespace OMA.S_oeis_a093964

open PowerSeries BigOperators

/-- OEIS A093964: `a(n) = ∑_{k=1}^n k * k! * C(n, k)` (with `a(0) = 0`). -/
def a093964 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, k * Nat.factorial k * Nat.choose n k

/-- Conjecture on OEIS A093964:
The generating function `A(x) = ∑_{n ≥ 0} a(n) x^n` satisfies `1 + x * A(x) = T(0)`
(equivalently `A(x) = T(0)/x - 1/x`), where the family `T : ℕ → ℚ⟦X⟧` satisfies the
continued-fraction recurrence
`T(k) = 1 - x^2 * (k + 1)^2 / (x^2 * (k + 1)^2 - (1 - 2*(k + 1)*x) * (1 - 2*(k + 2)*x) / T(k + 1))`
(expressed without division as
`(x^2 * (k + 1)^2 * T(k + 1) - (1 - 2*(k + 1)*x) * (1 - 2*(k + 2)*x)) * (T(k) - 1) = - x^2 * (k + 1)^2 * T(k + 1)`
with `T(k)(0) = 1`). -/
theorem main :
    ∀ T : ℕ → PowerSeries ℚ,
      (∀ k, PowerSeries.coeff 0 (T k) = 1) →
      (∀ k,
        (PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * T (k + 1) -
          (1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X) *
          (1 - PowerSeries.C (2 * ((k + 2 : ℕ) : ℚ)) * PowerSeries.X)) * (T k - 1) =
        -(PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * T (k + 1))) →
      T 0 = 1 + PowerSeries.X * PowerSeries.mk (fun n => (a093964 n : ℚ)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093964

-- END oeis-a093964
