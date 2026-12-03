import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a098275

/-!
# A098275: Coefficients in a simultaneous approximation to Li(2,-1) and Li(3,-1).

Source: https://oeis.org/A098275
Credit: @rpabani

The source gives the formula
a(n) = Sum_{i=0..n} Sum_{j=0..n} C(n, i)^2*C(n, j)^2*C(n+i, n)*C(i+j, i), with offset 0,
which is used here as the definition. It reproduces the listed terms 1, 8, 264, 13040.

Conjecture (F. Chapoton, Jan 28 2026, in OEIS A098275): a(n) is divisible by n+1.

The second conjecture in the source, about a fourth root of the generating function, is a separate
statement and is not included.
-/

namespace OMA.S_oeis_a098275

/-- OEIS A098275, by the double sum formula given in the entry. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    n.choose i ^ 2 * n.choose j ^ 2 * (n + i).choose n * (i + j).choose i

theorem main : ∀ n : ℕ, (n + 1) ∣ a n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a098275

-- END oeis-a098275

-- BEGIN oeis-a098301

/-!
# A098301: Member r=16 of the family of Chebyshev sequences S_r(n) defined in A092184.

Source: https://oeis.org/A098301
Credit: @luciusacarr

The entry records the formula line labelled as a conjecture (Creighton Dement, Nov 01 2004):
`4*A007655(n+1) + A046184(n) = A055793(n+2) + a(n+1)`, where `a = A098301`.

Reading of the source (all offsets are the current OEIS offsets):
* A098301 (offset 0, data 0, 1, 16, 225, 3136, ...): the member `r = 16` of the Chebyshev family
  `S_r(n) = 2*(T(n,(r-2)/2) - 1)/(r-4)` of A092184, i.e. `a(n) = (T(n,7) - 1)/6` with `T` the
  Chebyshev polynomial of the first kind (as stated in the entry).
* A007654 (offset 1, data 0, 3, 48, 675, ...): numbers `k` such that the standard deviation
  `sqrt(k*(k+1)/12)` of `1, ..., k` is an integer, i.e. `12 ∣ k*(k+1)` and `k*(k+1)/12` is a
  perfect square; `A007654(n)` is the `n`-th such `k` (1-indexed).
* A007655 (offset 1, data 0, 1, 14, 195, ...): `A007655(n) = sqrt(A007654(n)*(A007654(n)+1)/12)`,
  the standard deviation of A007654.
* A046184 (offset 1, data 1, 9, 121, ...): indices `m ≥ 1` of octagonal numbers `m*(3m-2)` that
  are squares; `A046184(n)` is the `n`-th such index.
* A055793 (offset 1, data 0, 1, 4, 49, ...): numbers `k` such that `k` and `floor(k/3)` are both
  squares; `A055793(n)` is the `n`-th such `k`.
* The identity is asserted for every `n ≥ 1` (`A046184(0)` does not exist), over the integers.
-/

namespace OMA.S_oeis_a098301

/-- A098301 (offset 0): `a(n) = (T(n,7) - 1)/6`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ((Polynomial.Chebyshev.T ℤ (n : ℤ)).eval 7 - 1) / 6

/-- `k` is a term of A007654: the standard deviation `sqrt(k*(k+1)/12)` of `1, ..., k` is an
integer. -/
def IsA007654 (k : ℕ) : Prop := 12 ∣ k * (k + 1) ∧ IsSquare (k * (k + 1) / 12)

/-- A007654, 1-indexed. -/
noncomputable def A007654 (n : ℕ) : ℕ := Nat.nth IsA007654 (n - 1)

/-- A007655: the standard deviation of `1, ..., A007654(n)`. -/
noncomputable def A007655 (n : ℕ) : ℕ := Nat.sqrt (A007654 n * (A007654 n + 1) / 12)

/-- `m` is a term of A046184: `m ≥ 1` and the octagonal number `m*(3m-2)` is a square. -/
def IsA046184 (m : ℕ) : Prop := 1 ≤ m ∧ IsSquare (m * (3 * m - 2))

/-- A046184, 1-indexed. -/
noncomputable def A046184 (n : ℕ) : ℕ := Nat.nth IsA046184 (n - 1)

/-- `k` is a term of A055793: `k` and `floor(k/3)` are both squares. -/
def IsA055793 (k : ℕ) : Prop := IsSquare k ∧ IsSquare (k / 3)

/-- A055793, 1-indexed. -/
noncomputable def A055793 (n : ℕ) : ℕ := Nat.nth IsA055793 (n - 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      4 * (A007655 (n + 1) : ℤ) + A046184 n = A055793 (n + 2) + a (n + 1) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a098301

-- END oeis-a098301

-- BEGIN oeis-a098520

/-!
# A098520: E.g.f. exp(x)*BesselI(1,4*x)/2.

Source: https://oeis.org/A098520
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A098520 (R. J. Mathar, Dec 11 2011):
(n-1)*(n+1)*a(n) - n*(2n-1)*a(n-1) - 15*n*(n-1)*a(n-2) = 0.

Conventions:
* The sequence has offset 0 (data 0, 1, 2, 15, 52, 285, 1206, 6027, ...) and a(n) is n! times
  the coefficient of x^n in the exponential generating function exp(x)*BesselI(1,4*x)/2.
* BesselI(v,z) is the modified Bessel function of the first kind, with the power series
  BesselI(v,z) = Sum_{k>=0} (z/2)^(2k+v) / (k! * (k+v)!). Hence
  BesselI(1,4*x)/2 = Sum_{k>=0} 4^k * x^(2k+1) / (k! * (k+1)!).
  `b n` below is the coefficient of x^n in this series: 4^((n-1)/2) / (((n-1)/2)! * ((n+1)/2)!)
  for odd n and 0 for even n.
* exp(x) is the formal power series `PowerSeries.exp ℚ` and the product is the product of
  formal power series over `ℚ`.
* a(n) is defined as a rational number (it is an integer).
* The source gives no range for n. The recurrence is asserted for every `n ≥ 2`, which is
  exactly the range in which all the indices n, n-1, n-2 are at least the offset 0.
* The identity is stated in `ℚ`, with the natural number `n` cast to `ℚ`, so the subtractions
  in the polynomial coefficients are exact.
-/

namespace OMA.S_oeis_a098520

/-- The coefficient of x^n in BesselI(1,4*x)/2 = Sum_{k>=0} 4^k * x^(2k+1) / (k!*(k+1)!). -/
def b (n : ℕ) : ℚ :=
  if Odd n then
    (4 : ℚ) ^ ((n - 1) / 2) / ((((n - 1) / 2).factorial : ℚ) * (((n + 1) / 2).factorial : ℚ))
  else 0

/-- A098520 (offset 0): n! times the coefficient of x^n in exp(x)*BesselI(1,4*x)/2. -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.exp ℚ * PowerSeries.mk b)

/-- For every `n ≥ 2`, (n-1)*(n+1)*a(n) - n*(2n-1)*a(n-1) - 15*n*(n-1)*a(n-2) = 0. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    ((n : ℚ) - 1) * ((n : ℚ) + 1) * a n - (n : ℚ) * (2 * (n : ℚ) - 1) * a (n - 1)
      - 15 * (n : ℚ) * ((n : ℚ) - 1) * a (n - 2) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a098520

-- END oeis-a098520

-- BEGIN oeis-a098521

/-!
# A098521: E.g.f. exp(x)*BesselI(2,2*sqrt(2)*x)/2.

Source: https://oeis.org/A098521
Credit: @vivanpoddar

The sequence (offset 0) begins 0, 0, 1, 3, 14, 50, 195, 721, 2716, ...
The entry gives the generating function
  (1-2*x-3*x^2-(1-x)*sqrt(1-2*x-7*x^2))/(8*x^2*sqrt(1-2*x-7*x^2))
(see the entry). It is used here as the definition: a(n) is the coefficient of x^n of that series, where
the square root is the power series with constant term 1 (the binomial series (1 + X)^(1/2) evaluated
at the radicand minus 1). With R = -7*x^2 - 2*x + 1 the series is, in normalised form,
  (-7*x^3 + 5*x^2 + 3*x - 1 + (-3*x^2 - 2*x + 1)*sqrt(R)) / (-56*x^4 - 16*x^3 + 8*x^2),
which is the expression used below (the division by x^2 is the shift of the index by 2).
Expanding it reproduces the data of the entry.

The conjecture (R. J. Mathar, Dec 08 2011) reads
  Conjecture: (n+2)*a(n) -(4n+3)*a(n-1) -3*(2n+1)*a(n-2) +(20n-29)*a(n-3) +21*(n-3)*a(n-4)=0
It involves a(n-4) and the offset is 0, so it is stated for n >= 4.
-/

namespace OMA.S_oeis_a098521

open PowerSeries

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - 7 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A098521: the coefficient of x^n in the generating function of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff (n + 2)
    ((-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3 + (1 - 2 * X - 3 * X ^ 2) * S)
      * (8 - 16 * X - 56 * X ^ 2 : PowerSeries ℚ)⁻¹)

/-- The conjectured recurrence for A098521. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 2) * a n + (-4 * (n : ℚ) - 3) * a (n - 1) + (-6 * (n : ℚ) - 3) * a (n - 2)
      + (20 * (n : ℚ) - 29) * a (n - 3) + (21 * (n : ℚ) - 63) * a (n - 4) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a098521

-- END oeis-a098521

-- BEGIN oeis-a098530

/-!
# A098530: Solid partitions of n+1 shrinkable to a solid partition of n in k ways

Source: https://oeis.org/A098530
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

T(n, k) counts solid partitions of n+1 that can be shrunk in k ways to a solid partition of n
by removing 1 element from it.
Conjecture: The first column T(n, 1) equals the beheaded A007426, i.e. tau_4(n+1).
-/

namespace OMA.S_oeis_a098530

def IsSolidPartition (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  S.card = n ∧
  ∀ a b c d a' b' c' d', (a, b, c, d) ∈ S →
    a' ≤ a → b' ≤ b → c' ≤ c → d' ≤ d → (a', b', c', d') ∈ S

noncomputable def numShrinkings (n : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  Set.ncard {T : Finset (ℕ × ℕ × ℕ × ℕ) | IsSolidPartition n T ∧ T ⊆ S}

noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {S : Finset (ℕ × ℕ × ℕ × ℕ) | IsSolidPartition (n + 1) S ∧ numShrinkings n S = k}

noncomputable def tau4 (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ |
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
    t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = n}

theorem main :
    ∀ n : ℕ, 1 ≤ n → T n 1 = tau4 (n + 1) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a098530

-- END oeis-a098530
