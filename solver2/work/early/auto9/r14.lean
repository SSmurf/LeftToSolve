import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a097083

/-!
# A097083: Positive k with a unique permutation p of {1..k} such that i + p(i) is Fibonacci

Source: https://oeis.org/A097083
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

Positive values of k such that there is exactly one permutation p of (1, 2, ..., k)
such that i + p(i) is a Fibonacci number for 1 <= i <= k.
Conjecture: a(n) = floor(F(n+3)/sqrt(5)), where F(n) = A000045(n) are Fibonacci numbers.
-/

namespace OMA.S_oeis_a097083

def IsFib (m : ℕ) : Prop :=
  ∃ r : ℕ, Nat.fib r = m

def HasUniqueFibPerm (k : ℕ) : Prop :=
  ∃! p : Equiv.Perm (Fin k), ∀ i : Fin k, IsFib ((i.val + 1) + ((p i).val + 1))

theorem main :
    {k : ℕ | 0 < k ∧ HasUniqueFibPerm k} =
      Set.range (fun n : ℕ => Nat.floor ((Nat.fib (n + 4) : ℝ) / Real.sqrt 5)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097083

-- END oeis-a097083

-- BEGIN oeis-a097155

/-!
# A097155: Numbers that reach the fixed point 89 under iteration of f(x) = reverse(x) - maxdigit(x)

Source: https://oeis.org/A097155
Credit: @xor2k

Formalizes the OEIS A097155 conjecture: It is conjectured that 0 and 89 are the only fixed points
of f, where f(x) = reverse(x) - maxdigit(x).

Conventions:
* `f` acts on nonnegative integers `x : ℕ`; `reverse(x)` reads the decimal digits of `x` backwards
  (leading zeros of the result drop out, so `reverse(120) = 21`), as in the Mathematica program
  `FromDigits[Reverse[IntegerDigits[n]]]`. Digits come from `Nat.digits 10`.
* `maxdigit(x)` is the largest decimal digit (`0` for `x = 0`).
* `reverse(x) ≥ maxdigit(x)` always holds, so the natural subtraction in `f` is the true value.
* The remark in the same comment that 89 is the first number that does not reach zero is a
  stated fact, not a conjecture, and is not formalized here.
-/

namespace OMA.S_oeis_a097155

/-- Decimal reversal: the number whose decimal digits are those of `x` in reverse order. -/
def rev (x : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 x).reverse

/-- Largest decimal digit of `x` (`0` for `x = 0`). -/
def maxDigit (x : ℕ) : ℕ :=
  (Nat.digits 10 x).foldr max 0

/-- The map `f(x) = reverse(x) - maxdigit(x)`. -/
def f (x : ℕ) : ℕ :=
  rev x - maxDigit x

/-- The only fixed points of `f` are `0` and `89`. -/
theorem main :
    ∀ x : ℕ, f x = x ↔ x = 0 ∨ x = 89 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097155

-- END oeis-a097155

-- BEGIN oeis-a097180

/-!
# A097180: Mathar's recurrence

Source: https://oeis.org/A097180
Credit: @ivillar

Status: recorded in the entry as a conjecture; no proof or verification is noted there.

A097180 (offset 0): row sums of triangle A097179, in which the n-th row polynomial R_n(y) is formed from the initial (n+1) terms of g.f. A077860(y)^(n+1), where R_n(1/2) = 4^n for all n>=0;
data 1, 7, 52, 395, 3036, 23506, 182904, 1428387, 11185900, 87789702, 690212744, 5434455182, ...

Conjecture (R. J. Mathar, Nov 16 2012):
n*(n-1)*(n+1)*a(n) -12*n*(2*n-1)*(n-1)*a(n-1) +12*(n-1) * (16*n^2-32*n+17)*a(n-2)
-16*(4*n-5)*(4*n-7)*(2*n-3)*a(n-3) = 0.

Formalization: The entry gives the g.f. A(x) = 2/((1-8*x) + (1-8*x)^(3/4)), and this closed form is used as the definition
here. T is the formal power series over ℚ with T^4 = 1-8*x and constant term 1, that is T = (1-8x)^(1/4)
(the constant term selects the branch of the root); and G is determined by G*((1-8*x) + T^3) = 2 (its
constant term 1 is recorded as a hypothesis);
a(n) = [x^n] G. The recurrence involves a(n-3), so it is stated for n ≥ 3; it is checked by the data, for
example at n = 3: (24)*(395) + (-360)*(52) + (1560)*(7) + (-1680)*(1) = 0.
-/

namespace OMA.S_oeis_a097180

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A097180, for n ≥ 3. -/
theorem main : ∀ T G : ℚ⟦X⟧, T ^ 4 = 1 - 8 * X →
    coeff 0 T = 1 →
    G * ((1 - 8 * X) + T ^ 3) = 2 →
    coeff 0 G = 1 →
    ∀ n : ℕ, 3 ≤ n →
      (-(n : ℚ) + (n : ℚ) ^ 3) * coeff n G + (-12 * (n : ℚ) + 36 * (n : ℚ) ^ 2 - 24 * (n : ℚ) ^ 3) * coeff (n - 1) G +
        (-204 + 588 * (n : ℚ) - 576 * (n : ℚ) ^ 2 + 192 * (n : ℚ) ^ 3) * coeff (n - 2) G + (1680 - 3424 * (n : ℚ) + 2304 * (n : ℚ) ^ 2 - 512 * (n : ℚ) ^ 3) * coeff (n - 3) G = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097180

-- END oeis-a097180

-- BEGIN oeis-a097188

/-!
# A097188: Mathar's recurrence

Source: https://oeis.org/A097188
Credit: @ivillar

Status: recorded in the entry as a conjecture; no proof or verification is noted there.

A097188 (offset 0): g.f. A(x) satisfies A057083(x*A(x)) = A(x) and so equals the ratio of the g.f.s of any two adjacent diagonals of triangle A097186;
data 1, 3, 15, 90, 594, 4158, 30294, 227205, 1741905, 13586859, 107459703, 859677624, ...

Conjecture (R. J. Mathar, Nov 16 2012):
(n+1)*a(n) +3*(-3*n+1)*a(n-1) = 0.

Formalization: A057083 has g.f. 1/(1 - 3*x + 3*x^2), so the condition A057083(x*A(x)) = A(x) reads
1/(1 - 3*x*A + 3*x^2*A^2) = A. G is the formal power series over ℚ with G*(1 - 3*x*G + 3*x^2*G^2) = 1; this
equation determines G, and its constant term is 1;
a(n) = [x^n] G. The recurrence involves a(n-1), so it is stated for n ≥ 1; it is checked by the data, for
example at n = 1: (2)*(3) + (-6)*(1) = 0.
-/

namespace OMA.S_oeis_a097188

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A097188, for n ≥ 1. -/
theorem main : ∀ G : ℚ⟦X⟧, G * (1 - 3 * X * G + 3 * X ^ 2 * G ^ 2) = 1 →
    ∀ n : ℕ, 1 ≤ n →
      (1 + (n : ℚ)) * coeff n G + (3 - 9 * (n : ℚ)) * coeff (n - 1) G = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097188

-- END oeis-a097188

-- BEGIN oeis-a097189

/-!
# A097189: Mathar's recurrence

Source: https://oeis.org/A097189
Credit: @ivillar

Status: recorded in the entry as a conjecture; no proof or verification is noted there.

A097189 (offset 0): row sums of triangle A097186, in which the n-th row polynomial R_n(y) is formed from the initial (n+1) terms of g.f. A057083(y)^(n+1), where R_n(1/3) = 3^n for all n >= 0;
data 1, 7, 55, 451, 3781, 32131, 275563, 2378971, 20640907, 179791327, 1571002291, 13762897435, ...

Conjecture (R. J. Mathar, Nov 16 2012):
n*(n-1)*a(n) - (19*n-18)*(n-1)*a(n-1) + 9*(11*n^2-31*n+22)*a(n-2) - 9*(3*n-4)*(3*n-5)*a(n-3) = 0.

Formalization: The entry gives the g.f. A(x) = 3/((1-9*x) + 2*(1-9*x)^(2/3)), and this closed form is used as the
definition here. T is the formal power series over ℚ with T^3 = 1-9*x and constant term 1, that is
T = (1-9x)^(1/3); and G is determined by G*((1-9*x) + 2*T^2) = 3 (its constant term 1 is recorded as a
hypothesis);
a(n) = [x^n] G. The recurrence involves a(n-3), so it is stated for n ≥ 3; it is checked by the data, for
example at n = 3: (6)*(451) + (-78)*(55) + (252)*(7) + (-180)*(1) = 0.
-/

namespace OMA.S_oeis_a097189

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A097189, for n ≥ 3. -/
theorem main : ∀ T G : ℚ⟦X⟧, T ^ 3 = 1 - 9 * X →
    coeff 0 T = 1 →
    G * ((1 - 9 * X) + 2 * T ^ 2) = 3 →
    coeff 0 G = 1 →
    ∀ n : ℕ, 3 ≤ n →
      (-(n : ℚ) + (n : ℚ) ^ 2) * coeff n G + (-18 + 37 * (n : ℚ) - 19 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (198 - 279 * (n : ℚ) + 99 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-180 + 243 * (n : ℚ) - 81 * (n : ℚ) ^ 2) * coeff (n - 3) G = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a097189

-- END oeis-a097189
