import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a097192

/-!
# A097192: Mathar's recurrence

Source: https://oeis.org/A097192
Credit: @ivillar

Status: recorded in the entry as a conjecture; no proof or verification is noted there.

A097192 (offset 0): main diagonal of triangle A097190, in which the n-th row polynomial R_n(y) is formed from the initial (n+1) terms of g.f. A097191(y)^(n+1), where R_n(1/3) = 9^n for all n>=0;
data 1, 24, 612, 15912, 417690, 11027016, 292215924, 7764594552, 206732329947, 5512862131920, 147193418922264, 3934078651195056, ...

Conjecture (R. J. Mathar, Nov 16 2012):
n*a(n) +3*(1-9*n)*a(n-1) = 0.

Formalization: The entry gives the g.f. A(x) = 1/(1-27*x)^(8/9). G is the formal power series over ℚ with constant term 1
and G^9*(1-27*x)^8 = 1, that is the ninth root of 1/(1-27x)^8 with constant term 1 (over ℚ the constant
term of such a root is necessarily 1; it is recorded as a hypothesis);
a(n) = [x^n] G. The recurrence involves a(n-1), so it is stated for n ≥ 1; it is checked by the data, for
example at n = 1: (1)*(24) + (-24)*(1) = 0.
-/

namespace OMA.S_oeis_a097192

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A097192, for n ≥ 1. -/
theorem main : ∀ G : ℚ⟦X⟧, coeff 0 G = 1 →
    G ^ 9 * (1 - 27 * X) ^ 8 = 1 →
    ∀ n : ℕ, 1 ≤ n →
      ((n : ℚ)) * coeff n G + (3 - 27 * (n : ℚ)) * coeff (n - 1) G = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097192

-- END oeis-a097192

-- BEGIN oeis-a097204

/-!
# A097204: Mathar's recurrence for the binomial transform of n! - 1

Source: https://oeis.org/A097204
Credit: @ivillar

A033312(n) = n! - 1. A097204 (offset 0) is its binomial transform,
a(n) = Sum_{k=0..n} C(n,k)*(k! - 1); data 0, 0, 1, 8, 49, 294, 1893, 13572, 109345, ...

Conjecture (R. J. Mathar, Nov 16 2012):
a(n) + (-n-5)*a(n-1) + (5*n+3)*a(n-2) + 4*(-2*n+3)*a(n-3) + 4*(n-3)*a(n-4) = 0.

Formalization: the terms are integers, and the recurrence is stated for every n ≥ 4, the range in
which a(n-4) is defined.
-/

namespace OMA.S_oeis_a097204

/-- a(n) = ∑_{k=0}^{n} C(n,k) (k! - 1), the binomial transform of A033312. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((k.factorial : ℤ) - 1)

/-- Mathar's conjectured recurrence. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    a n + (-(n : ℤ) - 5) * a (n - 1) + (5 * (n : ℤ) + 3) * a (n - 2) +
      4 * (-2 * (n : ℤ) + 3) * a (n - 3) + 4 * ((n : ℤ) - 3) * a (n - 4) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097204

-- END oeis-a097204

-- BEGIN oeis-a097243

/-!
# A097243: Expansion of 1 + 32 * (eta(q^4) / eta(q))^8 in powers of q

Source: https://oeis.org/A097243
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Expansion of 1 + 32 * (eta(q^4) / eta(q))^8 = 1 + 32 * q * Prod_{n>=1} ((1 + q^n)*(1 + q^(2*n)))^8
in powers of q.
Conjecture: Sum_{k>=0} a(k) / exp(k*Pi) = 3.
-/

namespace OMA.S_oeis_a097243

noncomputable def polyTrunc (k : ℕ) : Polynomial ℤ :=
  1 + 32 * Polynomial.X *
    ∏ n ∈ Finset.Icc 1 k, ((1 + Polynomial.X ^ n) * (1 + Polynomial.X ^ (2 * n))) ^ 8

noncomputable def a (k : ℕ) : ℤ :=
  (polyTrunc k).coeff k

theorem main :
    HasSum (fun k : ℕ => (a k : ℝ) / Real.exp ((k : ℝ) * Real.pi)) 3 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097243

-- END oeis-a097243

-- BEGIN oeis-a097267

/-!
# A097267: Least diagonal with a specified number of primitive quadruples

Source: https://oeis.org/A097267
-- Credit: @julianibarz

Statement:
Conjecture: a(15)=a(38)=0.

Conventions:
- OEIS offset is 0,2: the sequence starts at n = 0, with a(0) = 1.
- A quadruple has positive integer legs x ≤ y ≤ z, diagonal d, and
  x² + y² + z² = d², with gcd(x,y,z,d) = 1. Permutations are counted once;
  equal legs are allowed. This follows the counting program in A097266,
  the counting sequence linked by the source.
- a(n) is the least positive diagonal with exactly n such quadruples,
  or zero when none exists. The infimum of an empty set of naturals is zero.
- Every positive diagonal is eligible; the definition imposes no parity
  restriction and does not replace the sequence by its conjectured values.
-/

namespace OMA.S_oeis_a097267

def primitiveQuadrupleCount (d : ℕ) : ℕ :=
  ((Finset.Icc 1 (d - 1)).sum fun z =>
    (Finset.Icc 1 z).sum fun y =>
      ((Finset.Icc 1 y).filter fun x =>
        x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 ∧
          Nat.gcd (Nat.gcd (Nat.gcd x y) z) d = 1).card)

noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ primitiveQuadrupleCount d = n}

theorem main : a 15 = 0 ∧ a 38 = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097267

-- END oeis-a097267

-- BEGIN oeis-a097324

/-!
# OEIS A097324: numbers n such that A067655(n) is different from A049606(n)

Source: https://oeis.org/A097324
Credit: Sudharsan Rajendiran

A067655(n) is the denominator of the coefficient of `x^n` in `exp(2x/(1-x))` and A049606(n) is the
largest odd divisor of `n!`. A097324 lists the `n` with A067655(n) ≠ A049606(n)
(14, 18, 23, 25, 29, 35, 36, 40, ...). As the entry notes, equivalently, the denominator of
`2^n/n!` differs from the denominator of `Sum_{k=1..n} C(n-1,k-1) * 2^k/k!` (the latter sum is the
coefficient of `x^n` in `exp(2x/(1-x))`, and the denominator of `2^n/n!` is the largest odd divisor
of `n!` since the 2-adic valuation of `n!` is less than `n`). The entry conjectures that the
sequence is infinite, that the sequence and its complement equipartition `ℕ`, and that the
difference between consecutive members never exceeds 7. We state all three, as a conjunction.

Conventions: we use the equivalent characterization above, for `n ≥ 1` (offset 1), with
denominators of rationals in lowest terms (`Rat.den`). Equipartition is stated as: the proportion
of members among `1, ..., N` tends to `1/2`. The gap claim is stated as: every member `n` is
followed by another member `m` with `n < m ≤ n + 7`.
-/

namespace OMA.S_oeis_a097324

/-- `n ≥ 1` is in A097324: the denominator of `Sum_{k=1..n} C(n-1,k-1) 2^k/k!` differs from the
denominator of `2^n/n!`. -/
abbrev InSeq (n : ℕ) : Prop :=
  1 ≤ n ∧ (∑ k ∈ Finset.Icc 1 n, ((Nat.choose (n - 1) (k - 1) : ℚ) * 2 ^ k / (Nat.factorial k : ℚ))).den ≠
    ((2 : ℚ) ^ n / (Nat.factorial n : ℚ)).den

theorem main :
    Set.Infinite {n : ℕ | InSeq n} ∧
    Filter.Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter InSeq).card : ℝ) / N)
      Filter.atTop (nhds (1 / 2)) ∧
    (∀ n : ℕ, InSeq n → ∃ m : ℕ, n < m ∧ m ≤ n + 7 ∧ InSeq m) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097324

-- END oeis-a097324
