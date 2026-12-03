import Mathlib
set_option maxHeartbeats 40000

-- BEGIN oeis-a398769

/-!
# OEIS A398769

Chai Wah Wu conjectured that every odd natural number divisible by the product
of its decimal digits times their sum contains the digit 1.

Source: https://oeis.org/A398769
-/

namespace OMA.S_oeis_a398769

theorem main : ∀ k : ℕ, k % 2 = 1 →
    (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k →
    1 ∈ Nat.digits 10 k := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a398769

-- END oeis-a398769

-- BEGIN oeis-a399051

/-!
# OEIS A399051: a Fortunate-type function for the odd primorial

Source: https://oeis.org/A399051
Credit: Sudharsan Rajendiran

A399051(n) (offset 3) is the least even number `c` such that `prime(n)#/2 - c` is a prime greater
than `prime(n)`. Hossein Sadeghpour (Aug 2026) conjectures that `a(n) < prime(n)^2` always, in analogy
with Fortune's conjecture. We state this for all `n ≥ 3`.

Conventions: `prime n` is the `n`-th prime with `prime 1 = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`;
`prime(n)#` is Mathlib's `primorial (prime n)`, the product of the primes `≤ prime n`. The candidates
`c` are positive even naturals (`c = 0` never qualifies since `prime(n)#/2` is composite for `n ≥ 3`);
natural subtraction is harmless because a truncated value `0` is not prime. A valid `c` always exists
(any prime strictly between `prime n` and `prime(n)#/2` gives one), so `sInf` is not degenerate.
-/

namespace OMA.S_oeis_a399051

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A399051(n): the least positive even `c` with `prime(n)#/2 - c` a prime greater than `prime n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {c : ℕ | 0 < c ∧ Even c ∧ (primorial (prime n) / 2 - c).Prime ∧
    prime n < primorial (prime n) / 2 - c}

/-- Conjecture: `a(n) < prime(n)^2` for all `n ≥ 3`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → a n < prime n ^ 2 := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a399051

-- END oeis-a399051

-- BEGIN oeis-a399381

/-!
# A common limit for two squarefree hitting-time averages

Aidan Markey conjectures that the averages of the first `N` terms of
OEIS A399381 and A399382 converge to the same real number as `N` tends
to infinity. Both sequences start at index one.

Sources: https://oeis.org/A399381 and https://oeis.org/A399382
(OEIS Foundation, CC BY-SA 4.0).
Credit: @wtho704
-/

namespace OMA.S_oeis_a399381

open Filter
open scoped BigOperators Topology

/-- A399381 at a positive index `n`. -/
noncomputable def minusTerm (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Squarefree (k * n - 1)}

/-- A399382 at a positive index `n`. -/
noncomputable def plusTerm (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Squarefree (k * n + 1)}

theorem main : ∃ c : ℝ,
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (minusTerm n : ℝ)) / (N : ℝ))
      atTop (𝓝 c) ∧
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (plusTerm n : ℝ)) / (N : ℝ))
      atTop (𝓝 c) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a399381

-- END oeis-a399381

-- BEGIN oeis-a399492

/-!
# OEIS A399492: growth of the step-echo sequence

Source: https://oeis.org/A399492
Credit: @gblacher2
-/

open Filter
open scoped Asymptotics

namespace OMA.S_oeis_a399492

/-- The terms from index zero through the given index, inclusive. -/
def termsThrough : ℕ → Array ℕ
  | 0 => #[0]
  | 1 => #[0, 1]
  | n + 2 =>
      let previous := termsThrough (n + 1)
      let last := previous[n + 1]!
      let gap := last - previous[n]!
      let indices := Finset.range (n + 2)
      let pairs := (indices ×ˢ indices).filter fun (i, j) =>
        i < j ∧ previous[j]! - previous[i]! = gap
      previous.push (last + 1 + pairs.card)

def a (n : ℕ) : ℕ := (termsThrough n)[n]!

theorem main :
    (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a399492

-- END oeis-a399492

-- BEGIN oeis-a399669

/-!
# Goldbach partitions in OEIS A399669

Jaspal Gupta's conjecture in OEIS A399669 (November 14, 2026).
Source: https://oeis.org/A399669 (OEIS Foundation, CC BY-SA 4.0).
Formalization: @sturdy4days.

For a prime p below an even integer, its only possible partner in a
Goldbach partition is the difference between the integer and p.
-/

namespace OMA.S_oeis_a399669

theorem main : ∀ n : ℕ, 105 < n → ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧
    ¬ (2 * n - p).Prime ∧ (2 * n + 2 - p).Prime := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a399669

-- END oeis-a399669

-- BEGIN oeis-a399681

/-!
# Surjectivity of a greedy coprimality sequence

Source: https://oeis.org/A399681
Conjecture: Scott R. Shannon

The list after k transitions holds the first k + 1 terms, most
recent first. The comparison in nextValues uses the preceding term's
one-based position. The least admissible term has not occurred before.
-/

namespace OMA.S_oeis_a399681

def nextValues (index : ℕ) (history : List ℕ) (last : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ x ∉ history ∧
    (if last ≤ index then ¬ x.Coprime last else x.Coprime last)}

noncomputable def history : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2, 1]
  | k + 2 =>
    let seen := history (k + 1)
    sInf (nextValues (k + 2) seen (seen.headD 2)) :: seen

theorem main : ∀ x : ℕ, 0 < x → ∃ k : ℕ, (history k).headD 1 = x := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a399681

-- END oeis-a399681

-- BEGIN oeis-a400473

/-!
# OEIS A400473: qualifying divisors of primorials

Source: https://oeis.org/A400473
Conjectures: Alain Rocchelli.

The prime index is one-based. For the n-th primorial P, a(n) is the
least positive divisor d for which either P/d+d or P/d-d is prime.
Natural subtraction preserves this test because a nonpositive difference
cannot be prime. The bound below the n-th prime is expressed by the
existence of a qualifying divisor below that prime. This avoids treating
the default infimum of an empty set as a genuine sequence value.
-/

namespace OMA.S_oeis_a400473

noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

noncomputable def primorial (n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 n, primeAt i

def Qualifies (P d : ℕ) : Prop :=
  0 < d ∧ d ∣ P ∧ ((P / d + d).Prime ∨ (P / d - d).Prime)

noncomputable def a (n : ℕ) : ℕ := sInf {d : ℕ | Qualifies (primorial n) d}

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, Qualifies (primorial n) d ∧ d < primeAt n) ∧
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) /
        (∑ n ∈ Finset.Icc 1 N, (primeAt n : ℝ))) Filter.atTop (nhds 0) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a400473

-- END oeis-a400473

-- BEGIN oeis-a400506

/-!
# OEIS A400506

Sources: https://oeis.org/A400506 and https://oeis.org/A295741

Here `a n` is the least divisor giving a prime difference, with the
source's special value `a 1 = 1`. The auxiliary sequence `b` is
A295741, defined using the prime sum. The arithmetic mean is expressed
by the equivalent inequality with both sides multiplied by two.
-/

open Filter Finset
open scoped Topology

namespace OMA.S_oeis_a400506

noncomputable def primorial (n : ℕ) : ℕ :=
  ∏ i ∈ range n, Nat.nth Nat.Prime i

theorem main :
    ∃ a b : ℕ → ℕ, a 1 = 1 ∧
      (∀ n > 1, IsLeast
        {d : ℕ | 0 < d ∧ d ∣ primorial n ∧ Nat.Prime (primorial n / d - d)}
        (a n)) ∧
      (∀ n > 0, IsLeast
        {d : ℕ | 0 < d ∧ d ∣ primorial n ∧ Nat.Prime (primorial n / d + d)}
        (b n) ∧ a n + b n < 2 * Nat.nth Nat.Prime (n - 1)) ∧
      Tendsto (fun N : ℕ =>
        (∑ i ∈ range N, (a (i + 1) : ℝ)) /
          (∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ))) atTop (𝓝 0) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a400506

-- END oeis-a400506

-- BEGIN oeis-a401001

/-!
# A401001: Numbers k such that the sum of digits of k in base b is not prime for any base b in the range 2 <= b <= floor(sqrt(k)).

Source: https://oeis.org/A401001
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A401001 (Guido Avagliano, Oct 12 2026): Conjectured to
be finite, with 1650 being the last term.

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 4, 8, 16, 64, 114, 190, 204, 294, 366, ...).
* The sum of digits of k in base b is the sum of the list `Nat.digits b k`. The range 2 <= b <=
  floor(sqrt(k)) is written as 2 <= b and b^2 <= k. The terms are the positive integers k such
  that this digit sum is not prime for every such b.
* `Finite, with 1650 being the last term` is stated as: every term is at most 1650.
-/

namespace OMA.S_oeis_a401001

/-- The conjecture recorded in A401001. -/
theorem main : ∀ k : ℕ, 0 < k →
    (∀ b : ℕ, 2 ≤ b → b ^ 2 ≤ k → ¬ (Nat.digits b k).sum.Prime) → k ≤ 1650 := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401001

-- END oeis-a401001

-- BEGIN oeis-a401046

/-!
# A401046: Squares that are sums of two primes differing by 6

Source: https://oeis.org/A401046
Credit: @gblacher2
-/

namespace OMA.S_oeis_a401046

/-- The set of squares that are sums of two primes differing by 6 is infinite. -/
theorem main :
    {n : ℕ | ∃ k p : ℕ, n = k ^ 2 ∧ n = p + (p + 6) ∧ p.Prime ∧ (p + 6).Prime}.Infinite := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401046

-- END oeis-a401046

-- BEGIN oeis-a401145

/-!
# A401145: partitions of n into distinct parts with n + (product of the parts) prime

Source: https://oeis.org/A401145

A401145 (offset 1): `a(n)` is the number of partitions of `n` into distinct parts such that `n`
plus the product of the parts is prime: 1, 0, 1, 1, 1, 1, 3, 1, 3, 2, …  For example `a(7) = 3`:
the partitions of 7 into distinct parts are `7`, `6+1`, `5+2`, `4+3`, `4+2+1`, with `7 + product`
equal to 14, 13, 17, 19, 15 respectively, and exactly 13, 17 and 19 are prime. Also `a(2) = 0`:
the only partition of 2 into distinct parts is 2 itself, and `2 + 2 = 4` is composite.

Conjecture (Akash Suresh, Oct 16 2026): `a(n) > 0` for all `n` except for `n = 2`. The entry
notes that this holds for `n ≤ 170`.

`a(n) > 0` says exactly that some partition of `n` into distinct parts has `n + product` prime.
The statement is the equivalence, for every `n ≥ 1`: such a partition exists if and only if
`n ≠ 2`. (That `a(2) = 0` is a one-line computation, shown in the entry's example; the open
content is the existence for all other `n`.)

Conventions: a partition of `n` into distinct parts is a finite set `s` of positive integers
with sum `n` (`Finset ℕ`), and the product of the parts is `∏ x ∈ s, x`.
-/

namespace OMA.S_oeis_a401145

theorem main :
    ∀ n : ℕ, 0 < n →
      ((∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x)) ↔
        n ≠ 2) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401145

-- END oeis-a401145

-- BEGIN oeis-a401478

/-!
# A401478: Numbers that are not the sum of at most seven 6-full numbers.

Source: https://oeis.org/A401478
Credit: @keiichisince1986-bot

A401478 is the sequence `a(n)` named in the title. The entry states:
Erdős and Ivić conjectured that every sufficiently large integer is the sum of at most r+1 r-full
numbers; for r = 6 this would imply that this sequence is finite. (The statement below is the
conjecture that the sequence is finite.)

Conventions:
- An `r`-full number is a positive integer `x` such that `p^r` divides `x` for every prime `p` dividing `x`;
  `1` is `r`-full (it is a term of A036967 and A069492). `IsFull r x`.
- A sum of at most `7` such numbers is the sum of a list of length `≤ 7` of them.
-/

namespace OMA.S_oeis_a401478

/-- `x` is `r`-full: positive, and every prime dividing it divides it to the `r`-th power. -/
def IsFull (r x : ℕ) : Prop := 0 < x ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ^ r ∣ x

theorem main :
    {n : ℕ | ¬ ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, IsFull 6 x) ∧ l.sum = n}.Finite := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401478

-- END oeis-a401478

-- BEGIN oeis-a401688

/-!
# Alternating opposite residues among consecutive primes

Source: https://oeis.org/A401688
Original conjecture: https://www.primepuzzles.net/conjectures/conj_092.htm
Conjecture: Paolo P. Lava

A string of length k starts at the zero-based prime index i.
Divisibility of each adjacent sum forces the residues to alternate
between the first residue and its additive inverse.
-/

namespace OMA.S_oeis_a401688

theorem main : ∀ m k : ℕ, 0 < m → 1 < k → ∃ i : ℕ,
    ∀ j : ℕ, j + 1 < k → m ∣ Nat.nth Nat.Prime (i + j) + Nat.nth Nat.Prime (i + j + 1) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401688

-- END oeis-a401688

-- BEGIN oeis-a401736

/-!
# Unbounded diagonal of the greedy square coloring

Source: https://oeis.org/A401736
Conjecture: Alper Ferudun

Each of the finitely many permissible side lengths forbids at most
one color, so the infimum chooses the least permitted natural number.
-/

namespace OMA.S_oeis_a401736

open Function
open scoped Classical

noncomputable def color (x y : ℕ) : ℕ :=
  sInf {c : ℕ | ∀ d : ℕ, ∀ _hd : 0 < d ∧ d ≤ x ∧ d ≤ y,
    ¬ (color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c)}
termination_by x + y
decreasing_by all_goals omega

theorem main : ∀ c : ℕ, ∃ n : ℕ, c < color n n := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401736

-- END oeis-a401736

-- BEGIN oeis-a401787

/-!
# A401787: a(n) is the number of prime quadruplets (q, q+2, q+6, q+8) with q strictly between p+8 and 2*(p+8), where p = A007530(n).

Source: https://oeis.org/A401787
Credit: @gblacher2

Conjecture (OEIS A401787): a(n) >= 1 for all n >= 5.

OEIS indexes A007530 and A401787 from 1, so `A007530 n = Nat.nth IsPrimeQuadruplet (n - 1)`.
A finite list of quadruplets would not make the statement vacuous: its last member, with
index at least 5, would have `a n = 0`.
-/

namespace OMA.S_oeis_a401787

/-- `q` starts a prime quadruplet `(q, q + 2, q + 6, q + 8)` (the terms of A007530). -/
def IsPrimeQuadruplet (q : ℕ) : Prop :=
  q.Prime ∧ (q + 2).Prime ∧ (q + 6).Prime ∧ (q + 8).Prime

/-- A007530(n), the first member of the `n`-th prime quadruplet (1-indexed). -/
noncomputable def A007530 (n : ℕ) : ℕ :=
  Nat.nth IsPrimeQuadruplet (n - 1)

/-- A401787(n): the number of prime quadruplets `(q, q + 2, q + 6, q + 8)` with
`p + 8 < q < 2 * (p + 8)`, where `p = A007530 n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {q : ℕ | A007530 n + 8 < q ∧ q < 2 * (A007530 n + 8) ∧ IsPrimeQuadruplet q}.ncard

theorem main : ∀ n : ℕ, 5 ≤ n → 1 ≤ a n := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401787

-- END oeis-a401787

-- BEGIN oeis-a401805

/-!
# OEIS A401805: exceptions with the smaller twin prime as anchor

Source: https://oeis.org/A401805
Conjecture: Serhat Güven.

The entry conjectures that its twelve listed primes exhaust the exceptions.
For a prime p congruent to 1 modulo 6, a representation uses a positive
k and the smaller prime q of a twin pair, with p = k*(k+1) + q.
Any such k is at most sqrt(p). A value k*(k+1) exceeding p makes the
natural difference zero, which fails the primality test.
-/

namespace OMA.S_oeis_a401805

def HasRepresentation (p : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 p.sqrt,
    let q := p - k * (k + 1)
    q.Prime ∧ (q + 2).Prime

def IsException (p : ℕ) : Prop :=
  p.Prime ∧ p % 6 = 1 ∧ ¬ HasRepresentation p

theorem main :
    {p : ℕ | IsException p} =
      ({739, 907, 1579, 2851, 3607, 4153, 6073, 7789, 10663, 12637, 18451, 46807} :
        Set ℕ) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401805

-- END oeis-a401805

-- BEGIN oeis-a401895

/-!
# A401895: Number of distinct decimal digits in the product of n and its digit reversal

Source: https://oeis.org/A401895
Credit: @niclorusso

Conjecture (in the comments of A401895): For 1 <= n < 10^6, a(n) = 1 only for n = 1, 2, 3. It is
conjectured that these are the only such indices.

Conventions:
* The sequence has offset 1. R(n) is the decimal digit reversal of n:
  `Nat.ofDigits 10 (Nat.digits 10 n).reverse` (`Nat.digits 10 n` lists the decimal digits of n,
  least significant first).
* a(n) is the number of distinct decimal digits of n * R(n): `(Nat.digits 10 (n * R n)).toFinset.card`.
* "these are the only such indices" is stated as: for n >= 1, a(n) = 1 if and only if n is 1, 2
  or 3.
-/

namespace OMA.S_oeis_a401895

/-- The decimal digit reversal of `n`. -/
def R (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- A401895: the number of distinct decimal digits of `n * R(n)`. -/
def a (n : ℕ) : ℕ := (Nat.digits 10 (n * R n)).toFinset.card

/-- The conjecture on A401895: for `n >= 1`, `a n = 1` exactly for `n = 1, 2, 3`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n = 1 ∨ n = 2 ∨ n = 3) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a401895

-- END oeis-a401895

-- BEGIN oeis-a402036

/-!
# OEIS A402036: preperiod under Chowla's function

Source: https://oeis.org/A402036
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the preperiod of `n` under Chowla's function (A048050), or `-1` if `n` is not eventually
periodic (offset 1: `1, 1, 1, 2, 1, 2, 1, 3, 2, 2, …`). Chowla's function `c(n)` is the sum of
the divisors of `n` other than `1` and `n`; `0` is treated as a fixed point, so reaching `0` ends
the orbit (e.g. `4 → 2 → 0`, `a(4) = 2`; `92 → 75 → 48 → 75`, `a(92) = 1`). The entry states the
conjecture: `a(n) ≥ 0` for all `n ≥ 1` (verified through `10^8`).

Conventions:
* `c(n) = Σ_{d ∣ n, 1 < d < n} d`, so `c(1) = c(p) = 0` for primes `p`; with Mathlib's
  conventions also `c(0) = 0`, making `0` the fixed point of the entry.
* `a(n) ≥ 0` means that the orbit of `n` is eventually periodic: `c^[i+p] n = c^[i] n` for some
  `i` and some period `p ≥ 1`.
-/

namespace OMA.S_oeis_a402036

/-- Chowla's function A048050: the sum of the divisors of `n` other than `1` and `n`. -/
def chowla (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors.filter (1 < ·), d

/-- The conjecture stated in the entry: every orbit of Chowla's function, from `n ≥ 1`, is
eventually periodic. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a402036

-- END oeis-a402036

-- BEGIN oeis-a402276

/-!
# Thirty primes in a later cluster with gaps at most ten

Source: https://oeis.org/A402276
Author: Jwalin Bhatt

The initial cluster ends at 113. A later cluster has at least thirty
members exactly when thirty consecutive primes beyond 113 have all
twenty-nine consecutive gaps at most ten.
-/

namespace OMA.S_oeis_a402276

theorem main : ∃ i : ℕ, 113 < Nat.nth Nat.Prime i ∧
    ∀ j : ℕ, j < 29 → Nat.nth Nat.Prime (i + j + 1) ≤ Nat.nth Nat.Prime (i + j) + 10 := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a402276

-- END oeis-a402276

-- BEGIN oeis-a402459

/-!
# A402459: no base-three solution

Source: https://oeis.org/A402459
Credit: @rodolfoquint

OEIS conjectures that no positive square without the digit 2 in base 3 remains
square after every digit is increased by 1. The reported search through 16
digits is evidence for the conjecture, not a restriction on its quantifiers.

The source uses positive squares (its search requires x >= 1). `Nat.digits`
gives the canonical representation without leading zeros; both it and
`Nat.ofDigits` use least-significant-digit-first order. Excluding digit 2
ensures that increasing each digit by 1 causes no carries.
-/

namespace OMA.S_oeis_a402459

theorem main :
    ¬ ∃ m : ℕ, 0 < m ∧ IsSquare m ∧
      2 ∉ Nat.digits 3 m ∧
      IsSquare (Nat.ofDigits (3 : ℕ) ((Nat.digits 3 m).map (fun d => d + 1))) := by
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | aesop)

end OMA.S_oeis_a402459

-- END oeis-a402459
