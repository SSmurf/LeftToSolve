import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a094336

/-!
# A094336: Product of next n numbers divided by the largest factorial divisor.

Source: https://oeis.org/A094336
Credit: @EmircanEsen

Conjecture (OEIS A094336): a(n) > 1 for n > 4.

Formalization notes:
* The positive integers are cut into consecutive blocks of lengths `1, 2, 3, …`: block `n` is
  `T(n-1)+1, …, T(n)` with `T(k) = k(k+1)/2`. For example block 5 is `11, …, 15` and block 6 is
  `16, …, 21` (the OEIS examples).
* `a n` is the block product divided by the largest factorial `k!` dividing it. Since `k! ∣ P`
  forces `k! ≤ P`, the set of such `k` is bounded and `sSup` is a true maximum. These definitions
  reproduce the OEIS data `1, 1, 1, 1, 3003, 969, 16445, …`.
* `a n > 1` says exactly that the block product is not itself a factorial. Among `n < 400` only
  `n = 1, 2, 3, 4` give a factorial.
-/

namespace OMA.S_oeis_a094336

/-- The product of block `n`: the `n` consecutive integers after `n(n-1)/2`. -/
def blockProd (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, (n * (n - 1) / 2 + 1 + i)

/-- The largest `k` with `k! ∣ blockProd n`. -/
noncomputable def largestFact (n : ℕ) : ℕ := sSup {k : ℕ | k.factorial ∣ blockProd n}

/-- A094336, offset 1: the block product divided by its largest factorial divisor. -/
noncomputable def a (n : ℕ) : ℕ := blockProd n / (largestFact n).factorial

/-- For every `n > 4`, `a n > 1`. -/
theorem main : ∀ n : ℕ, 4 < n → 1 < a n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094336

-- END oeis-a094336

-- BEGIN oeis-a094420

/-!
# A094420: Generalized ordered Bell numbers Bo(n,n).

Source: https://oeis.org/A094420
Credit: @xor2k

Velin Yanev (Jul 27 2026), in the formula section of A094420:
  Conjecture: a(n) = polylog(-n, n/(n + 1))/(n + 1) for n > 0.
This is the complete conjecture of the row; it is the only conjecture of the entry.

Conventions:
* Offset 0 as in OEIS. The sequence is defined by the formula of the entry (Seiichi Manyama,
  Jun 12 2020), which is also what the Mathematica, PARI and Magma programs of the entry compute:
  a(n) = Sum_{k=0..n} k! * n^k * Stirling2(n, k), with Stirling2 the Stirling numbers of the
  second kind, here Mathlib's `Nat.stirlingSecond` (defined by the standard recurrence
  S(0,0) = 1, S(0,k+1) = 0, S(n+1,0) = 0, S(n+1,k+1) = (k+1)*S(n,k+1) + S(n,k)).
* The polylogarithm is Li_s(z) = Sum_{j >= 1} z^j / j^s for |z| < 1. For order s = -n with n a
  positive integer this is the convergent series Sum_{j >= 1} j^n * z^j, and the argument
  z = n/(n+1) lies in (0, 1), so polylog(-n, n/(n+1)) is the sum of that series; no analytic
  continuation is involved.
* The claim a(n) = polylog(-n, n/(n+1))/(n+1) is stated as: the series
  Sum_{j >= 0} j^n * (n/(n+1))^j of real numbers converges (unconditionally) and its sum is
  (n+1) * a(n), i.e. `HasSum` of the family with that value. The family is indexed by all
  natural numbers j >= 0; the j = 0 term is 0^n * 1 = 0 because n >= 1, so this is the same
  series as the one over j >= 1.
* The claim is asserted for every n >= 1 (n > 0), as in the conjecture.

Numerical check: a Python copy of the definition gives, for n = 0..19,
1, 1, 10, 219, 8676, 544505, 49729758, 6232661239, 1026912225160, 215270320769109,
55954905981282210, 17662898483917308083, 6655958151527584785900, 2951503248457748982755953,
1521436331153097968932487206, 902143190212525713006814917615,
609729139653483641913607434550800, 465964656815186762758947266546637197,
399797863367182694222398490311454777706, 382694977206197959702510312863837664576939;
compared with DATA: identical for the first 17 terms (all of DATA). Partial sums of the series
(6000 terms, floating point) divided by (n+1)*a(n) give 1 up to rounding for n = 1..7.
-/

namespace OMA.S_oeis_a094420

/-- A094420 (offset 0): a(n) = Sum_{k=0..n} k! * n^k * Stirling2(n, k). -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), k.factorial * n ^ k * Nat.stirlingSecond n k

/-- Yanev's conjecture: a(n) = polylog(-n, n/(n+1))/(n+1) for n > 0, with
polylog(-n, z) = Sum_{j >= 1} j^n z^j for |z| < 1. -/
theorem main : ∀ n : ℕ, 0 < n →
    HasSum (fun j : ℕ => (j : ℝ) ^ n * ((n : ℝ) / ((n : ℝ) + 1)) ^ j)
      (((n : ℝ) + 1) * (a n : ℝ)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094420

-- END oeis-a094420

-- BEGIN oeis-a094470

/-!
# A094470: Numbers k such that phi(k) | sigma_18(k).

Source: https://oeis.org/A094470
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

sigma_18(n) is the sum of the 18th powers of the divisors of n (A013966).
Conjecture: analogous sequences with any 4j+2 exponent instead of 18,
includes all terms of A015759 [with exponent=2].
-/

namespace OMA.S_oeis_a094470

/-- Sum of the `m`-th powers of the divisors of `k`. -/
def sigmaPow (m k : ℕ) : ℕ :=
  ∑ d ∈ k.divisors, d ^ m

theorem main :
    ∀ j k : ℕ, 1 ≤ k → Nat.totient k ∣ sigmaPow 2 k →
      Nat.totient k ∣ sigmaPow (4 * j + 2) k := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094470

-- END oeis-a094470

-- BEGIN oeis-a094603

/-!
# OEIS A094603: rightmost black runs in Rule 30

Source: https://oeis.org/A094603
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the length of the maximal run of rightmost black cells in the `n`-th row of Rule 30
started from a single black cell (offset 1: row `1` is the initial row). Conjecture (OEIS entry):
`a(n) = A094604(A007814(n))`, where `A007814(n)` is the `2`-adic valuation of `n` and
`A094604(k) = a(2^k)`.

Conventions:
* Rows are `ℤ → Bool` (`true` = black), `row 0` has a single black cell at `0`, and Rule 30 is
  `new(x) = old(x-1) xor (old(x) or old(x+1))`. Row `t` (the `(t+1)`-st row) is black at `x = t`
  and white beyond, so its rightmost run has length the least `j` with `row t (t - j)` white.
* So `a(n) = run (n - 1)`, and `main` reads `run (n - 1) = run (2^(v₂ n) - 1)` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a094603

/-- The rows of Rule 30 from a single black cell. -/
def row : ℕ → ℤ → Bool
  | 0, x => decide (x = 0)
  | t + 1, x => xor (row t (x - 1)) (row t x || row t (x + 1))

/-- Length of the run of black cells ending at position `t` in row `t`. -/
noncomputable def run (t : ℕ) : ℕ := sInf {j : ℕ | row t ((t : ℤ) - j) = false}

/-- `a(n) = a(2^(v₂ n))` for `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → run (n - 1) = run (2 ^ padicValNat 2 n - 1) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094603

-- END oeis-a094603

-- BEGIN oeis-a094759

/-!
# A094759: Least k <= n such that n * sigma(k) = k * sigma(n)

Source: https://oeis.org/A094759
Credit: @AkiRA-COM-FP

Formalizes the OEIS A094759 conjecture (offset 1): there are infinitely many positive
integers `n` such that `a(n) < n`, where `a(n)` is the least positive integer `k <= n`
with `n * sigma(k) = k * sigma(n)`.
-/

namespace OMA.S_oeis_a094759

/-- The OEIS sequence A094759: least positive integer `k <= n` such that
`n * sigma(k) = k * sigma(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ k ≤ n ∧
    n * ArithmeticFunction.sigma 1 k = k * ArithmeticFunction.sigma 1 n}

/-- There are infinitely many positive integers `n` with `a(n) < n`. -/
theorem main :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ a n < n} := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094759

-- END oeis-a094759
