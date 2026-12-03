import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a094047

/-!
# A094047: Mathar's recurrence, corrected to n ≥ 6

Source: https://oeis.org/A094047
Credit: @ivillar

Status: corrected recurrence (n ≥ 6): fails as stated at n = 5 (the left side is 6 at n = 5 on the
OEIS data). The entry records the recurrence as a conjecture; no proof or verification is noted there.
`main` is the corrected recurrence (n ≥ 6), which is proved from the recurrence given in the entry by
Seiichi Manyama.

A094047 (offset 1): number of seating arrangements of n couples around a round table (up to rotations)
so that each person sits between two people of the opposite sex and no couple is seated together;
data 0, 0, 2, 12, 312, 9600, 416880, 23879520, 1749363840, 159591720960, ...

Conjecture (R. J. Mathar, Nov 02 2015):
a(n) +(-n^2+2*n-3)*a(n-1) -(n-2)*(n^2-3*n+5)*a(n-2) -3*(n-2)*(n-3)*a(n-3) +(n-2)*(n-3)*(n-4)*a(n-4) = 0.
(This is the first of the two recurrences conjectured in the entry on that date.)

Formalization: the entry gives the recurrence
a(n) = (n-1) * (n * (a(n-1) + a(n-2)) - 4 * (-1)^n * (n-3)!) for n > 3 (Seiichi Manyama, Jan 18 2020),
and this recurrence is used as the definition here, together with the listed initial terms
a(1) = 0, a(2) = 0, a(3) = 2. `main` is stated for every a : ℕ → ℚ with these initial values and this
recurrence for n ≥ 4; these conditions determine a(n) for all n ≥ 1. The sequence has offset 1 and the
conjectured recurrence involves a(n-4), so as stated it starts at n = 5, where it fails on the data:
(1)*(312) + (-18)*(12) + (-45)*(2) + (-18)*(0) + (6)*(0) = 6. It vanishes from n = 6 on, for example at
n = 6: (1)*(9600) + (-27)*(312) + (-92)*(12) + (-36)*(2) + (24)*(0) = 0.
-/

namespace OMA.S_oeis_a094047

/-- The corrected recurrence (n ≥ 6): Mathar's recurrence, which fails at n = 5. -/
theorem main : ∀ a : ℕ → ℚ, a 1 = 0 →
    a 2 = 0 →
    a 3 = 2 →
    (∀ n : ℕ, 4 ≤ n → a n = ((n : ℚ) - 1) *
      ((n : ℚ) * (a (n - 1) + a (n - 2)) - 4 * (-1 : ℚ) ^ n * ((n - 3).factorial : ℚ))) →
    ∀ n : ℕ, 6 ≤ n →
      a n + (-(n : ℚ) ^ 2 + 2 * (n : ℚ) - 3) * a (n - 1) -
        ((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 3 * (n : ℚ) + 5) * a (n - 2) -
        3 * ((n : ℚ) - 2) * ((n : ℚ) - 3) * a (n - 3) +
        ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * a (n - 4) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094047

-- END oeis-a094047

-- BEGIN oeis-a094287

/-!
# A094287: Number of (s(0), s(1), ..., s(n)) such that 0 < s(i) < 7 and |s(i) - s(i-1)| <= 1 for i = 1,2,...,n, s(0) = 1, s(n) = 1.

Source: https://oeis.org/A094287
Credit: @agchua

R. J. Mathar (Dec 20 2011), in the formula section of A094287:
  Conjecture: a(n)= +6*a(n-1) -10*a(n-2) +9*a(n-4) -2*a(n-5) -a(n-6) with g.f.
  -x*(-1+4*x-2*x^2-5*x^3+2*x^4+x^5) / ( (x^3+3*x^2-4*x+1)*(x^3-x^2-2*x+1) ).
The sequence has offset 0 (a(0) = 1 was prepended in 2023). A sequence s(0), ..., s(n) is a
function s : Fin (n+1) → ℕ; the condition 0 < s(i) < 7 is s i ∈ {1, ..., 6}, and
|s(i) - s(i-1)| ≤ 1 is written as two inequalities between s at i.castSucc and i.succ.
The recurrence is stated for n ≥ 6, where all its indices are terms.
The g.f. was written when the data started at a(1) = 1: its series is x + 2x^2 + 4x^3 + ...,
the sum of a(n) x^n over n ≥ 1 (with a(0) = 1 included the identity fails only at the
constant term). It is stated as an identity of formal power series over ℚ for that series:
(sum of a(n) x^n, n ≥ 1) * ((x^3+3x^2-4x+1)(x^3-x^2-2x+1)) = -x(-1+4x-2x^2-5x^3+2x^4+x^5).
-/

namespace OMA.S_oeis_a094287

/-- A094287(n): the number of s : Fin (n+1) → ℕ with all values in 1..6, s 0 = 1, s n = 1 and
consecutive values differing by at most 1. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 6).filter
    (fun s => s 0 = 1 ∧ s (Fin.last n) = 1 ∧
      ∀ i : Fin n, s i.succ ≤ s i.castSucc + 1 ∧ s i.castSucc ≤ s i.succ + 1)).card

/-- Mathar's conjecture: the recurrence (n ≥ 6) and the g.f. (for the terms with n ≥ 1). -/
theorem main : (∀ n : ℕ, 6 ≤ n → (a n : ℤ) = 6 * a (n - 1) - 10 * a (n - 2) + 9 * a (n - 4) -
      2 * a (n - 5) - a (n - 6)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 2 - 4 * PowerSeries.X + 1) *
          (PowerSeries.X ^ 3 - PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1)) =
      -PowerSeries.X * (-1 + 4 * PowerSeries.X - 2 * PowerSeries.X ^ 2 -
        5 * PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094287

-- END oeis-a094287

-- BEGIN oeis-a094288

/-!
# A094288: Number of (s(0), s(1), ..., s(n)) such that 0 < s(i) < 8 and |s(i) - s(i-1)| <= 1 for i = 1,2,...,n, s(0) = 1, s(n) = 1.

Source: https://oeis.org/A094288
Credit: @agchua

R. J. Mathar (Dec 20 2011), in the formula section of A094288:
  Conjecture: a(n)= +7*a(n-1) -15*a(n-2) +5*a(n-3) +15*a(n-4) -9*a(n-5) -3*a(n-6) +a(n-7) with g.f.
  -x*(1-5*x+5*x^2+6*x^3-7*x^4-2*x^5+x^6) / ( (x-1)*(x^2+2*x-1)*(x^4-4*x^3-2*x^2+4*x-1) ).
The sequence has offset 0 (a(0) = 1 was prepended in 2023). A sequence s(0), ..., s(n) is a
function s : Fin (n+1) → ℕ; the condition 0 < s(i) < 8 is s i ∈ {1, ..., 7}, and
|s(i) - s(i-1)| ≤ 1 is written as two inequalities between s at i.castSucc and i.succ.
The recurrence is stated for n ≥ 7, where all its indices are terms.
The g.f. was written when the data started at a(1) = 1: its series is x + 2x^2 + 4x^3 + ...,
the sum of a(n) x^n over n ≥ 1 (with a(0) = 1 included the series would differ only in its
constant term). It is stated as an identity of formal power series over ℚ for that series:
(sum of a(n) x^n, n ≥ 1) * ((x-1)(x^2+2x-1)(x^4-4x^3-2x^2+4x-1)) = -x(1-5x+5x^2+6x^3-7x^4-2x^5+x^6).
-/

namespace OMA.S_oeis_a094288

/-- A094288(n): the number of s : Fin (n+1) → ℕ with all values in 1..7, s 0 = 1, s n = 1 and
consecutive values differing by at most 1. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc 1 7).filter
    (fun s => s 0 = 1 ∧ s (Fin.last n) = 1 ∧
      ∀ i : Fin n, s i.succ ≤ s i.castSucc + 1 ∧ s i.castSucc ≤ s i.succ + 1)).card

/-- Mathar's conjecture: the recurrence (n ≥ 7) and the g.f. (for the terms with n ≥ 1). -/
theorem main : (∀ n : ℕ, 7 ≤ n → (a n : ℤ) = 7 * a (n - 1) - 15 * a (n - 2) + 5 * a (n - 3) +
      15 * a (n - 4) - 9 * a (n - 5) - 3 * a (n - 6) + a (n - 7)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) *
          (PowerSeries.X ^ 4 - 4 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 2 +
            4 * PowerSeries.X - 1)) =
      -PowerSeries.X * (1 - 5 * PowerSeries.X + 5 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3 -
        7 * PowerSeries.X ^ 4 - 2 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094288

-- END oeis-a094288

-- BEGIN oeis-a094291

/-!
# A094291: a(n) = maximal value of C(i, j) * C(n-j, n-i) for 0 <= j <= i <= n.

Source: https://oeis.org/A094291
Credit: @Squee451

Data (offset 1): 1, 2, 4, 9, 18, 40, 100, 225, 525, 1225, 3136, 7056, 17640, 44100, 108900, ...

Conjecture (M. F. Hasler, Sep 02 2026, in the entry's comments): "I conjecture that the maximum
value is always reached for i = n-k where k=j or k=j+1, cf. FORMULA."

This statement is that sentence: for every n >= 1 there are j and k with k = j or k = j+1 such
that the pair (i, j) = (n-k, j) is admissible (j <= n-k, i.e. j + k <= n) and
C(n-k, j) * C(n-j, k) equals the maximum a(n). (For example a(5) = 18 = C(3,1) * C(4,2) with
j = 1, k = 2, and a(4) = 9 = C(3,1) * C(3,1) with j = k = 1.)
"Reached" is read as "attained at such a pair", not as "attained only at such pairs".
The entry's formula section contains a stronger conjecture of the same author (bounds on j(n) and
a rule for when j and k increase) and a conjectured limit; they are not part of this statement.
-/

namespace OMA.S_oeis_a094291

/-- The product `C(i, j) * C(n-j, n-i)`. -/
def value (n i j : ℕ) : ℕ := i.choose j * (n - j).choose (n - i)

/-- `a(n)`: the maximum of `value n i j` over `0 ≤ j ≤ i ≤ n`. -/
def a (n : ℕ) : ℕ :=
  (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun p => p.2 ≤ p.1).sup
    fun p => value n p.1 p.2

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ j k : ℕ, (k = j ∨ k = j + 1) ∧ j + k ≤ n ∧ value n (n - k) j = a n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094291

-- END oeis-a094291

-- BEGIN oeis-a094303

/-!
# Mathar's recurrence identity for A094303

Source: https://oeis.org/A094303
Conjecture: R. J. Mathar, April 24, 2007.
Proof in the OEIS entry: Petros Hadjicostas, May 11, 2020.

The sequence starts with a(1) = 1 and a(2) = 2. For n ≥ 2,
a(n+1) equals a(n) times the sum of a(1) through a(n-1).
The pair below stores the current term and that preceding sum.
In the companion recurrence both sequences start at 1. The next
values are their sum and their product respectively. Its first
coordinate is A003686, denoted u.
-/

namespace OMA.S_oeis_a094303

def state : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | k + 1 =>
      let (current, previousSum) := state k
      (current * previousSum, previousSum + current)

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => (state k).1

def companion : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
      let (currentSum, currentProduct) := companion k
      (currentSum + currentProduct, currentSum * currentProduct)

def u (n : ℕ) : ℕ := (companion (n - 1)).1

theorem main : ∀ n : ℕ, 3 ≤ n → a n = u (n + 1) - u n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094303

-- END oeis-a094303
