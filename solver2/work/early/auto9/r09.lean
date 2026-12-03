import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a094822

/-!
Source: https://oeis.org/A094822
Source text: https://github.com/oeis/oeisdata/blob/main/seq/A094/A094822.seq
Related source: https://oeis.org/A046716
Credit: @Heart-galaxy

Expanding the defining e.g.f. exp(3x)/(1-3x)^(1/3) gives the exact integer
coefficient formula used below. The denominator's binomial-series coefficient
at i is q(i)/i!, where q(i)=Product_{r=0..i-1}(3r+1); multiplication by
exp(3x) then gives the finite sum over i+j=n.

Both assertions in the imported text are retained: Mathar's recurrence and
Bala's eventual periodicity modulo each positive integer. Bala records the
recurrence as proved on October 27, 2026, and states the periodicity there.
The offset is zero, so the recurrence's full common domain is n>=2.
-/

namespace OMA.S_oeis_a094822

def q (n : ℕ) : ℤ := (Finset.range n).prod (fun j => 3*(j:ℤ)+1)

def weight (n : ℕ) (ij : ℕ × ℕ) : ℤ :=
  (n.choose ij.1:ℤ)*((3:ℤ)^ij.2*q ij.1)

def a (n : ℕ) : ℤ := ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, weight n ij

theorem main :
    (∀ n : ℕ, 2 ≤ n → a n-(3*(n:ℤ)+1)*a (n-1)+9*((n:ℤ)-1)*a (n-2)=0) ∧
    (∀ k : ℕ, 0<k → ∃ N p : ℕ, 0<p ∧ ∀ n, N ≤ n →
      Int.ModEq (k:ℤ) (a (n+p)) (a n)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094822

-- END oeis-a094822

-- BEGIN oeis-a094863

/-!
# OEIS A094863, the extremal distinct LCS conjecture

The words attaining the proposed maximum at even lengths are prefixes of
12341234... and 43214321... . We allow every relative starting phase, which
also covers reversing a finite prefix. A word is counted only once, regardless
of how often it embeds. Natural-number letters allow any finite alphabet.

Sources: https://oeis.org/A094863 and https://oeis.org/A094858.
-/

namespace OMA.S_oeis_a094863

def common (x y : List ℕ) : Finset (List ℕ) :=
  x.sublists.toFinset ∩ y.sublists.toFinset

def lcsLength (x y : List ℕ) : ℕ := (common x y).sup List.length

def lcsCount (x y : List ℕ) : ℕ :=
  ((common x y).filter fun w => w.length = lcsLength x y).card

def ascending (k n : ℕ) : List ℕ := (List.range n).map (· % k)

def descending (k phase n : ℕ) : List ℕ :=
  (List.range n).map fun i => (phase + k - i % k) % k

theorem main : ∀ m : ℕ, 0 < m → ∃ phase : Fin 4, ∀ x y : List ℕ,
    x.length = 2*m → y.length = 2*m →
    lcsCount x y ≤ lcsCount (ascending 4 (2*m)) (descending 4 phase.val (2*m)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094863

-- END oeis-a094863

-- BEGIN oeis-a094926

/-!
# The hexagonal spiral Fibonacci sequence, OEIS A094926

Use axial coordinates (u,v), where Scheucher's drawing uses (2u+v,v).
Ring r follows the boundary of -r ≤ u,v,u+v ≤ r+1, starting at (-r,r)
and ending at (-r,r+1). The r=0 ring is the initial triangle. The term at
index n+2 adds to its predecessor all previously written neighbors of that
predecessor, including index n. The multiplicative constant A258639 is
defined by Scheucher and Kotesovec as the first limit below. The companion
A094925 uses the same spiral with initial values 1,1 and a one-based offset.

Source: Yasutoshi Kohmoto, Manfred Scheucher, https://oeis.org/A094926 and https://oeis.org/A094925.
Scheucher's 2015 neighbor-order program: https://oeis.org/A094926/a094926.sage.txt.
-/
namespace OMA.S_oeis_a094926

def layer (n : ℕ) := (n/3).sqrt

def corner (r s : ℤ) : ℤ × ℤ :=
  if s ≤ r then (-r,r-s)
  else if s ≤ 2*r then (s-2*r,r-s)
  else if s ≤ 3*r+1 then (s-2*r,-r)
  else if s ≤ 4*r+1 then (r+1,s-4*r-1)
  else if s ≤ 5*r+2 then (5*r+2-s,s-4*r-1)
  else (5*r+2-s,r+1)

def pos (n : ℕ) : ℤ × ℤ :=
  corner (layer n) ((n:ℤ)-3*(layer n:ℤ)^2)

def neighbors (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1-1,p.2),(p.1,p.2-1),(p.1+1,p.2-1),(p.1+1,p.2),(p.1,p.2+1),(p.1-1,p.2+1)}

def a (seed : Bool) : ℕ → ℕ
  | 0 => if seed then 1 else 0
  | 1 => 1
  | n+2 => a seed (n+1) + ∑ i : Fin (n+1),
      if pos i ∈ neighbors (pos (n+1)) then a seed i else 0
termination_by n => n
decreasing_by all_goals omega

noncomputable def phi : ℝ := (1+Real.sqrt 5)/2

/-- At grid index n, the zero seed is term n of A094926 and the one seed
is term n+1 of A094925. Their proposed powers follow their respective offsets. -/
theorem main :
    (∃ c : ℝ, 0<c ∧ Filter.Tendsto (fun n : ℕ => (a false n:ℝ)/phi^n)
        Filter.atTop (nhds c)) ∧
    (∃ d : ℝ, 0<d ∧ Filter.Tendsto (fun n : ℕ => (a true n:ℝ)/phi^(n+1))
        Filter.atTop (nhds d)) := by (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a094926

-- END oeis-a094926

-- BEGIN oeis-a095116

/-!
# A095116: a(n) = prime(n) + n - 1.

Source: https://oeis.org/A095116
Credit: @agchua

Comment of A095116 by N. J. A. Sloane, Mar 28 2024, verbatim:
  On March 23 2024, Davide Rotondo sent me an email with the following conjecture.
  (I've simplified it a bit.)
  For a positive integer n, define a sequence b by b(0) = n; b(i) = n - pi(b(i-1)) for i >= 1,
  where pi(x) = number of primes <= x.
  The conjecture is that after some initial terms, b becomes periodic with period length 1 or 2,
  and the n for which the period is 2 are 3 together with the present sequence, that is,
  2, 3, 4, 7, 10, 15, 18, 23, 26, 31, 38, 41, 48, ...
The entry also contains a proof by Robert Israel (Mar 26 2024) of the periodicity part.

Formalised: pi is Nat.primeCounting, b n i is the sequence b for the start value n, and
A095116(m) = prime(m) + m - 1 for m >= 1 with prime(m) = Nat.nth Nat.Prime (m - 1)
(offset 1: 2, 4, 7, 10, ...). For every n >= 1: (1) there is N with b(i+2) = b(i) for all
i >= N (eventually periodic with period length 1 or 2); (2) the period is 2, that is, b is
not eventually constant, exactly when n = 3 or n is a term of A095116.
-/

namespace OMA.S_oeis_a095116

/-- b n 0 = n and b n (i + 1) = n - pi(b n i), with pi = Nat.primeCounting. -/
noncomputable def b (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => n - Nat.primeCounting (b n i)

/-- A095116(m) = prime(m) + m - 1, where prime(m) = Nat.nth Nat.Prime (m - 1) for m >= 1. -/
noncomputable def a (m : ℕ) : ℕ := Nat.nth Nat.Prime (m - 1) + m - 1

/-- Rotondo's conjecture: b is eventually periodic with period length 1 or 2, and it is not
eventually constant exactly for n = 3 and for the terms of A095116. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ N : ℕ, ∀ i : ℕ, N ≤ i → b n (i + 2) = b n i) ∧
    ((¬ ∃ N : ℕ, ∀ i : ℕ, N ≤ i → b n (i + 1) = b n i) ↔
      (n = 3 ∨ ∃ m : ℕ, 1 ≤ m ∧ n = a m)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a095116

-- END oeis-a095116

-- BEGIN oeis-a095121

/-!
# A095121: the least m > 0 with 2-adic valuation n of the Catalan number C(m)

Source: https://oeis.org/A095121
Credit: @ivillar

A095121 (offset 0): expansion of (1-x+2x^2)/((1-x)*(1-2x)); data 1, 2, 6, 14, 30, 62, 126, ...
Conjecture (L. Edson Jeffery): a(n) is the least m > 0 such that A007814(A000108(m)) = n,
where A000108 gives the Catalan numbers and A007814(x) is the 2-adic valuation of x.

Formalization notes.
* The denominator (1-x)*(1-2x) has constant coefficient 1, so it is a unit of ℤ⟦X⟧ and is
  inverted with PowerSeries.invOfUnit; a(n) is the coefficient of x^n of the quotient.
* A000108(m) is Mathlib's catalan m, and A007814 is padicValNat 2.
* The statement says: for every n, a(n) is a natural number m which is the least element of the
  set of k > 0 with padicValNat 2 (catalan k) = n.
-/

namespace OMA.S_oeis_a095121

open PowerSeries

/-- A095121: the coefficients of (1 - x + 2x^2)/((1 - x)(1 - 2x)). -/
noncomputable def a (n : ℕ) : ℤ :=
  coeff n ((1 - X + 2 * X ^ 2) * invOfUnit ((1 - X) * (1 - 2 * X)) 1 : PowerSeries ℤ)

/-- Jeffery's conjecture: a(n) is the least m > 0 such that the 2-adic valuation of the Catalan
number C(m) is n. -/
theorem main : ∀ n : ℕ, ∃ m : ℕ, (m : ℤ) = a n ∧
    IsLeast {k : ℕ | 0 < k ∧ padicValNat 2 (catalan k) = n} m := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a095121

-- END oeis-a095121
