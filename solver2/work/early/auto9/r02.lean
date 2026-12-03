import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a092287

/-!
# OEIS A092287: the prime factorization of Prod gcd(j,k) over a square and over a rectangle

Source: https://oeis.org/A092287 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @jleguina.

Entry (N. J. A. Sloane, based on a suggestion from Leroy Quet, Feb 03 2004), offset 0: a(n) =
Product_{j=1..n} Product_{k=1..n} gcd(j,k). Comment (Peter Bala, Apr 16 2007): Conjecture: Let p
be a prime and let ordp(n,p) denote the exponent of the highest power of p that divides n. For
example, ordp(48,2)=4, since 48=3*(2^4). Then we conjecture that the prime factorization of a(n)
is given by the formula: ordp(a(n),p) = (floor(n/p))^2 + (floor(n/p^2))^2 + (floor(n/p^3))^2 +
.... Comment (Charles R Greathouse IV, Apr 02 2013): The conjecture is correct. Comment (Andrey
Kaydalov, Mar 11 2019): Conjecture: For a product over a rectangle, f(n,m) = Product_{j=1..n}
Product_{k=1..m} gcd(j,k), a factorization similar to the one given above for the square case
takes place: ordp(f(n,m),p) = floor(n/p)*floor(m/p) + floor(n/p^2)*floor(m/p^2) + .... By way of
directly computing the values of f(n,m), it can be verified that the conjecture holds at least for
all 1 <= m <= n <= 200.

Formalization notes:
* ordp(x,p) is the p-adic valuation `padicValNat p x`, and a(n) = f(n,n).
* The sums are finite: floor(n/p^i) = 0 as soon as p^i > n, in particular for every i > n since
  p^i >= 2^i > i. So both sums are taken over i = 1, ..., n, which contains every nonzero term.
* `main` is the conjunction of both conjectures, the square case and the rectangle case, for
  every prime p and all n, m >= 0 (n = 0 or m = 0 gives the empty product 1, and both sides are 0).
* Controls: the definitions give a(0..9) = 1, 1, 2, 6, 96, 480, 414720, 2903040, 5945425920,
  4334215495680, as in the entry.
-/

namespace OMA.S_oeis_a092287

open Finset

/-- f(n, m) = prod_{j=1..n} prod_{k=1..m} gcd(j, k). -/
def f (n m : ℕ) : ℕ := ∏ j ∈ Icc 1 n, ∏ k ∈ Icc 1 m, Nat.gcd j k

/-- Bala's square case and Kaydalov's rectangle case, for every prime p. -/
theorem main :
    (∀ p : ℕ, p.Prime → ∀ n : ℕ,
      padicValNat p (f n n) = ∑ i ∈ Finset.Icc 1 n, (n / p ^ i) ^ 2) ∧
    (∀ p : ℕ, p.Prime → ∀ n m : ℕ,
      padicValNat p (f n m) = ∑ i ∈ Finset.Icc 1 n, (n / p ^ i) * (m / p ^ i)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092287

-- END oeis-a092287

-- BEGIN oeis-a092305

/-!
# A092305: Length of period of sequence of Genocchi number of first kind read modulo (2n+1).

Source: https://oeis.org/A092305
Credit: @xor2k

Benoit Cloitre (Feb 12 2004), in the formula section of A092305:
  Conjecture : a(n)= (2n+1)*prod(p | 2n+1, (p-1)/2)=(2n+1)/(-2)^omega(2n+1)*sum(d | 2n+1, d*mu(d))

REVIEW FLAG: this conjecture is FALSE (see the disproof). The entry's own DATA was evidently
produced by the conjectured formula, not by computing periods: the true period disagrees with
DATA (all 51 DATA terms equal the formula) at exactly 9 of the 51 DATA indices:
n = 10 (modulus 21: true period 21, DATA 63), 19 (39: 78 vs 234), 27 (55: 110 vs 550),
28 (57: 171 vs 513), 31 (63: 63 vs 189), 32 (65: 390 vs 780), 42 (85: 680 vs 1360),
45 (91: 546 vs 1638), 46 (93: 465 vs 1395), i.e. whenever the prime-power periods of 2n+1 are
not pairwise coprime. At these indices our definition (the true period) does NOT reproduce DATA;
at the other 42 indices it does.
The proof file proves unconditionally that 3 is a period modulo 3 and 21 is a period modulo 7,
hence that a(10) ≤ 21 (it divides 21), so a(10) ≠ 63 = DATA(10) is certified by the kernel.
Under the weaker reading that the formula gives some period (not necessarily the least), the
conjecture is not refuted by this file.

Conventions:
* Genocchi numbers of the first kind are A001469 (offset 1), signed, defined by the entry's
  formula A001469(k) = 2*(1-4^k)*B_(2k) with Mathlib's Bernoulli numbers (only even indices are
  used, so the sign convention for B_1 is irrelevant); the values are integers (-1, 1, -3, 17,
  -155, ...), here taken in ℚ. Congruence modulo m of these rational values is
  `AddCommGroup.ModEq` with modulus (m : ℚ), i.e. the difference is an integer multiple of m.
  The index k = 0 (value 0, not a term of A001469) never matters since periods are eventual.
* Period: t is a period modulo m if the residues are eventually periodic with period t
  (there is k₀ with G(k+t) ≡ G(k) for all k ≥ k₀). The sequences are NOT always purely periodic:
  modulo 9 the residues are 8, 1, 6, 8, 7, 3, 5, 4, 0, 2, 1, 6, ... (preperiod 1, period 9), and
  DATA a(4) = 9 is the eventual period, so the eventual reading is the one of the entry.
  a(n) is the least positive period (sInf; the set is nonempty for every m by the known
  periodicity of Genocchi numbers modulo m, otherwise sInf would give 0; the disproof does not
  use this). In the Python check, periods were searched up to formula+20 on 3*formula+60 terms.
* Readings checked numerically: only the signed, even-index (A001469) reading reproduces
  a(1) = 3 and a(3) = 21; the unsigned values have periods 6 mod 3 and 42 mod 7, and the
  all-index Genocchi numbers G_k (G_1 = 1, G_odd = 0, G_2k = A001469(k)) eventual periods 6 and 42.
  Modulo 21 the period is 21 (signed), 42 (other readings), never 63.
* omega is `ArithmeticFunction.cardDistinctFactors`, mu is `ArithmeticFunction.moebius`;
  the product (p-1)/2 over the odd primes p of 2n+1 is exact. Both equalities of the row are
  stated, the second one in ℚ; offset 0, all n ≥ 0.

Numerical check (Python, A001469 via 2(1-4^k)B_2k, matching the 19 DATA terms of A001469;
residues via a Seidel triangle checked against the Bernoulli formula): true eventual periods
for n = 0..19 are 1, 3, 10, 21, 9, 55, 78, 30, 136, 171, 21, 253, 50, 27, 406, 465, 165, 210,
666, 78; compared with DATA (51 terms, n = 0..50): identical except at the 9 indices above.
Preperiods are 0 except 1 for the moduli 9, 25, 27, 45, 49, 63, 75, 99 and 2 for 81.
-/

namespace OMA.S_oeis_a092305

/-- Genocchi numbers of the first kind A001469(k) = 2*(1-4^k)*B_(2k) (integers, in ℚ). -/
noncomputable def genocchi (k : ℕ) : ℚ := 2 * (1 - 4 ^ k) * bernoulli (2 * k)

/-- t is an (eventual) period of the Genocchi numbers read modulo m. -/
def IsPeriod (m t : ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, genocchi (k + t) ≡ genocchi k [PMOD (m : ℚ)]

/-- A092305 (offset 0): the length of the period of the Genocchi numbers modulo 2n+1. -/
noncomputable def a (n : ℕ) : ℕ := sInf {t : ℕ | 0 < t ∧ IsPeriod (2 * n + 1) t}

/-- The conjectured value (2n+1) * prod(p | 2n+1, (p-1)/2). -/
def formula (n : ℕ) : ℕ := (2 * n + 1) * ∏ p ∈ (2 * n + 1).primeFactors, (p - 1) / 2

/-- Cloitre's conjecture (both equalities). -/
theorem main : ∀ n : ℕ, a n = formula n ∧
    (formula n : ℚ) = (2 * n + 1) / (-2) ^ ArithmeticFunction.cardDistinctFactors (2 * n + 1) *
      ∑ d ∈ (2 * n + 1).divisors, (d : ℚ) * ArithmeticFunction.moebius d := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092305

-- END oeis-a092305

-- BEGIN oeis-a092434

/-!
John W. Layman's absolute-difference conjecture, OEIS A092434 (2004).
Source: https://oeis.org/A092434 (OEIS Foundation, CC BY-SA 4.0).
Positions are numbered from zero. Entry (r,i) uses only input positions i through i+r.
-/

namespace OMA.S_oeis_a092434

/-- Entry at position i after r successive rows of adjacent absolute differences. -/
def entry (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => w i
  | r + 1, i => Nat.dist (entry w r i) (entry w r (i + 1))

/-- A finite ternary word, extended by zeros beyond its last position. -/
def extend {n : ℕ} (w : Fin n → Fin 3) (i : ℕ) : ℕ :=
  if h : i < n then (w ⟨i, h⟩).val else 0

/-- Count words whose first entry in each successive row reproduces the word. -/
def fixedCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 3 =>
    ∀ i : Fin n, entry (extend w) i.val 0 = (w i).val)).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    fixedCount n = (n + 2) * 2 ^ ((n - 1) / 2) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092434

-- END oeis-a092434

-- BEGIN oeis-a092482

/-!
# OEIS A092482

A092482: the sequence contains no 3-term arithmetic progression, other than its initial terms
1, 2, 3. Definition: a(1) = 1, a(2) = 2, a(3) = 3; a(n) is the least k such that no three terms of
a(1), ..., a(n-1), k form an arithmetic progression, except for the first triple (1, 2, 3).
Data: 1, 2, 3, 6, 7, 14, 15, 17, 18, 36, 37, 39, 40, 45, 46, 48, 49, 98, ... (offset 1).

Conjecture (checked up to n = 512; a comment says it is correct): for n > 2,
a(n+2) = 1 + 2^floor(log_2(n)) + Sum_{k=1..n} (3^A007814(k) + 1)/2, where A007814(k) is the
2-adic valuation of k.

Formalization: the sequence is increasing, and a number x ≥ 4 is a term exactly when no two
smaller terms y < z form an arithmetic progression y, z, x (a number skipped by the greedy rule
completes such a progression, and a term is the largest of the terms so far, so it can only be the
largest member of a progression). `IsTerm x` says that x is a term, and `a n` is the n-th term in
increasing order (`Nat.nth` counts from 0). The summand (3^k + 1)/2 is an exact division
(3^k + 1 is even).
-/

namespace OMA.S_oeis_a092482

/-- `x` is a term of A092482: `x` is 1, 2 or 3, or `x ≥ 4` and no two smaller terms `y < z`
form an arithmetic progression `y, z, x`. -/
def IsTerm (x : ℕ) : Prop :=
  x = 1 ∨ x = 2 ∨ x = 3 ∨
    (4 ≤ x ∧ ∀ y < x, ∀ z < x, y < z → IsTerm y → IsTerm z → y + x ≠ 2 * z)

/-- A092482(n) for `n ≥ 1`: the `n`-th term in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- The conjecture: for `n > 2`,
`a(n+2) = 1 + 2^⌊log₂ n⌋ + ∑_{k=1}^{n} (3^{ν₂(k)} + 1)/2`. -/
theorem main : ∀ n : ℕ, 2 < n →
    a (n + 2) = 1 + 2 ^ Nat.log 2 n + ∑ k ∈ Finset.Icc 1 n, (3 ^ padicValNat 2 k + 1) / 2 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092482

-- END oeis-a092482

-- BEGIN oeis-a092484

/-!
# A092484: Expansion of Product_{m>=1} (1 + m^2*q^m).

Source: https://oeis.org/A092484
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

Conjecture: log(a(n)) ~ sqrt(2*n) * (log(2*n) - 2).
-/

namespace OMA.S_oeis_a092484

def a (n : ℕ) : ℕ :=
  ∑ s ∈ (Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n), ∏ m ∈ s, m ^ 2

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => Real.sqrt (2 * (n : ℝ)) * (Real.log (2 * (n : ℝ)) - 2)) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a092484

-- END oeis-a092484
