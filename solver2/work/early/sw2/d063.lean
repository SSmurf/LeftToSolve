import Mathlib
import FormalConjectures.ErdosProblems.«1052»
set_option maxHeartbeats 40000

-- ANC R Erdos1052.erdos_1052.R3
section

-- Reduction Erdos1052.erdos_1052.R3 of Erdős Problem 1052
-- Credit: @Salofe

/-!
# Erdős 1052: finiteness for bounded 2-adic valuation, and the bound

A number `n` is unitary perfect when the sum of its unitary divisors is `2 n`, that is
`∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

* `H1` (the theorem of Subbarao and Warren, 1966): for every `A` only finitely many unitary
  perfect numbers have 2-adic valuation at most `A`. Reason: if `n = 2 ^ a * m` with `m` odd,
  every odd prime power `q` exactly dividing `n` makes `1 + q` even, so `m` has at most `a + 1`
  prime factors; and an equation `∏ (1 + 1 / q_i) = 2` in a bounded number of unknowns has only
  finitely many solutions.
* `H2` (the open core): the 2-adic valuation of unitary perfect numbers is bounded.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3

/-- Subbarao and Warren: finitely many unitary perfect numbers below any bound on the exponent
of 2. -/
def H1 : Prop :=
  ∀ A : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n ≤ A}.Finite

/-- The open core: the exponent of 2 in a unitary perfect number is bounded. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3
end

-- ANC R Erdos1052.erdos_1052.R3.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1 of Erdos1052.erdos_1052.R3.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: few prime factors classified, many prime factors open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number `n`, that
is every `n` with `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

The unitary perfect numbers are split by their number of distinct prime factors.

* `H1` (a classical finite classification, Subbarao and Warren 1966): a unitary perfect number
  with at most three distinct prime factors is `6`, `60` or `90`. With `a < b < c` the unitary
  prime-power parts, the equation `(1 + a) (1 + b) (1 + c) = 2 a b c` forces `a ≤ 3`, then
  `b ≤ 6`, and the remaining linear equation in `c` leaves `(2, 5, 9)` and `(3, 4, 5)` once
  coprimality is used; one or two parts give only `(2, 3)`. Their exponents of `2` are at most 2.
* `H2` (the open core): the exponent of `2` is bounded on unitary perfect numbers with at least
  four distinct prime factors. All known unitary perfect numbers beyond `90` (`87360` and the
  larger ones) have at least five; whether there are infinitely many is open, and so is this.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1

/-- Unitary perfect numbers with at most three distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 3 → n = 6 ∨ n = 60 ∨ n = 90

/-- The open core: bounded exponent of 2 once there are at least four prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1
end

-- ANC R Erdos1052.erdos_1052.R3.H2.R1.H2.R2
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2 of Erdos1052.erdos_1052.R3.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: four, five and six prime factors classified, seven or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least four distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification after Subbarao and Warren 1966 and later work): the only unitary
  perfect number with four, five or six distinct prime factors is
  `87360 = 2 ^ 6 * 3 * 5 * 7 * 13`. In sorted integers `2 ≤ q_1 < ... < q_k` the equation has
  33 solutions for `k = 4`, 674 for `k = 5` and 39,849 for `k = 6`, and exactly one of all of
  them, `(3, 5, 7, 13, 64)`, is pairwise coprime. Its exponent of `2` is `6`.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least seven distinct prime factors. It is a restriction of the step, so not stronger. Wall
  showed that any further unitary perfect number has many more prime factors (the fifth known
  one has twelve); whether there are infinitely many unitary perfect numbers is open, and so is
  this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2

/-- The only unitary perfect number with four, five or six distinct prime factors is `87360`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 6 → n = 87360

/-- The open core: bounded exponent of 2 once there are at least seven prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2
end

-- ANC R Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3
section

/-! Reduction of step H2 of Erdos1052.erdos_1052.R3.H2.R1.H2.R2 (the 2-adic valuation a of n is
bounded over the unitary perfect numbers n with at least seven distinct prime factors).

Write n = 2^a * m with m = n / 2^a odd.  By the balance equation, the product of (1 + p^e) over
the prime powers p^e exactly dividing n equals 2 * n = 2^(a+1) * m, and for a > 0 the factor
1 + 2^a of the prime 2 is odd, so it divides m.  Hence 2^a < m: bounding the odd part bounds a.

H1 (a lemma, proved in a companion pull request): for every unitary perfect n with a > 0,
   2^a + 1 divides the odd part n / 2^a.
H2 (the core, reshaped): the odd part n / 2^a is bounded over the unitary perfect numbers with at
   least seven distinct prime factors.
main: if a = 0 there is nothing to show; otherwise a < 2^a < 2^a + 1 <= n / 2^a <= M. -/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3

-- For a unitary perfect number n with positive 2-adic valuation a, 2^a + 1 divides n / 2^a.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

-- The odd part n / 2^a is bounded over the unitary perfect numbers with at least seven
-- distinct prime factors.
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n / 2 ^ padicValNat 2 n ≤ M
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3
end

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R3
section

/-!
H1 reconstructs a positive integer from its canonical prime-power parts:
if every part is at most B, their product is at most B raised to the number
of distinct prime factors. H2 retains uniform bounds on both the number
and size of the odd part's prime-power parts. Main combines them using H1
to obtain a uniform bound for the odd part. These arithmetic boundedness
requirements remain open; the reconstruction inequality is proved here.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R3

def H1 : Prop :=
  ∀ n B : ℕ, 0 < n → (∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ B) →
    n ≤ B ^ n.primeFactors.card

def H2 : Prop :=
  ∃ K B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    let m := n / 2 ^ padicValNat 2 n
    m.primeFactors.card ≤ K ∧ ∀ p ∈ m.primeFactors, p ^ m.factorization p ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R3
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R3.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R3

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R3
section

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos1052.erdos_1052.R3.H2.R1.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3

open Finset
open scoped BigOperators

/-- First unconditional structural invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Second unconditional structural invariant (`H2`). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Open core equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H1
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H2
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H2
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R3

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: at most five prime factors bounded, six or more open

The node asks for a bound `A` on the exponent `a` of `2` in every unitary perfect number `n`
with at least four distinct prime factors, that is every `n` with `∏ (1 + q) = 2 n` over the
prime powers `q` exactly dividing `n`.

* `H1` (a Mertens-type product inequality, solid): a unitary perfect number with at most five
  distinct prime factors has `a ≤ 8`. Writing `n = 2 ^ a m` with `m` odd and dividing the equation
  by `n` gives `(1 + 2 ^ (-a)) ∏ (1 + 1 / q) = 2` over the at most four odd prime powers `q`. For
  four or fewer distinct odd primes the product is at most
  `(4 / 3) (6 / 5) (8 / 7) (12 / 11) = 768 / 385`, since every odd prime other than `3, 5, 7`
  is at least `11`; hence `1 + 2 ^ (-a) ≥ 770 / 768` and `2 ^ a ≤ 384`. (For instance `87360`
  has five prime factors and `a = 6`.)
* `H2` (the open core): the exponent of `2` is bounded on unitary perfect numbers with at least
  six distinct prime factors. The fifth known unitary perfect number has twelve; whether there are
  infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1

/-- Unitary perfect numbers with at most five distinct prime factors have `2`-adic valuation at
most `8`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 5 → padicValNat 2 n ≤ 8

/-- The open core: bounded exponent of `2` once there are at least six prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @LordMike
-- Port of reductions/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.

/-!
# Erdős 1052, the exponent of 2: six prime factors excluded, seven or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least six distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step in the line of Subbarao and Warren): no unitary perfect number
  has exactly six distinct prime factors. The equation `∏ (1 + q_i) = 2 ∏ q_i` has 39,849
  solutions in integers `2 ≤ q_1 < ... < q_6` (the largest entry is `4294967295`), and none of
  them is pairwise coprime.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least seven distinct prime factors. It is a restriction of the step, so not stronger. The
  fifth known unitary perfect number has twelve distinct prime factors; whether there are
  infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1

/-- No unitary perfect number has exactly six distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 6

/-- The open core: bounded exponent of 2 once there are at least seven prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @LordMike
-- Port of reductions/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.

/-!
# Erdős 1052, the exponent of 2: seven prime factors excluded, eight or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least seven distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step in the line of Subbarao, Warren and Wall): no unitary perfect number has exactly seven distinct prime factors.
  It is a finite statement: sorted pairwise coprime solutions of `∏ (1 + q_i) = 2 ∏ q_i` are
  enumerated by a bounded search. Two facts keep the search small. A prime dividing a chosen
  part cannot divide `∏ (1 + q_i)` more often than it divides `2 ∏ q_i`, because the other
  parts are coprime to it. And exactly one part is even, so it is a power of `2`. The five
  known unitary perfect numbers have 2, 3, 3, 5 and 12 distinct prime factors.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least eight distinct prime factors. It is a restriction of the step, so not stronger.
  Whether there are infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1

/-- No unitary perfect number has exactly seven distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 7

/-- The open core: bounded exponent of 2 once there are at least eight prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 8 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @LordMike
-- Port of reductions/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.H2.

/-!
# Erdős 1052: eight and nine prime factors excluded, ten or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least eight distinct prime factors. Write the unitary prime-power parts of a unitary perfect
number as `q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step; the nine-factor case is part of Wall's theorem of 1988 that a new
  unitary perfect number has at least nine odd prime-power components): no unitary perfect number has eight or nine distinct prime factors.
  It is a finite statement, proved by a bounded search over sorted pairwise coprime solutions of
  `∏ (1 + q_i) = 2 ∏ q_i`. The search uses that exactly one part is a power of `2`, the count of
  factors `2` on both sides, the fact that the reduced denominator of the running ratio divides
  the product of the remaining parts, and a pivot on a known prime of that denominator.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at least ten distinct prime
  factors. It is a restriction of the step, so not stronger. Whether there are infinitely many
  unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1

/-- No unitary perfect number has eight or nine distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 8 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → False

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2 of Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: four to eight prime factors classified, nine or more open

The step is the bounded-exponent statement for unitary perfect numbers with at least four
distinct prime factors, stated with two structural facts as premises. Those premises are not
needed here. Write the unitary prime-power parts of a unitary perfect number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification in the line of Subbarao, Warren and Wall): the only unitary perfect
  number with between four and eight distinct prime factors is `87360 = 2 ^ 6 * 3 * 5 * 7 * 13`.
  It is a finite statement: for each `k` from 4 to 8 the sorted pairwise coprime solutions of
  `∏ (1 + q_i) = 2 ∏ q_i` are enumerated by a bounded search, and the only one made of prime
  powers is `(3, 5, 7, 13, 64)`. Its exponent of `2` is `6`.
* `H2` (the open core): the bounded-exponent statement for unitary perfect numbers with at
  least nine distinct prime factors. It is a restriction of the step, so not stronger. The
  fifth known unitary perfect number has twelve distinct prime factors; whether there are
  infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2

/-- The only unitary perfect number with four to eight distinct prime factors is `87360`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 8 → n = 87360

/-- The open core: bounded exponent of 2 once there are at least nine prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2.H2
-- Credit: @Salofe

/-!
# Erdős 1052: nine prime factors excluded, ten or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least nine distinct prime factors. Write the unitary prime-power parts of a unitary perfect
number as `q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step; the nine-factor case is part of Wall's theorem of 1988 that a new
  unitary perfect number has at least nine odd prime-power components): no unitary perfect number has exactly nine distinct prime factors.
  It is a finite statement, proved by a bounded search over sorted pairwise coprime solutions of
  `∏ (1 + q_i) = 2 ∏ q_i`. The search uses that exactly one part is a power of `2`, the count of
  factors `2` on both sides, the fact that the reduced denominator of the running ratio divides
  the product of the remaining parts, and a pivot on a known prime of that denominator.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at least ten distinct prime
  factors. It is a restriction of the step, so not stronger. Whether there are infinitely many
  unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2_H2_R1

/-- No unitary perfect number has exactly nine distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 9

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3
-- Credit: @Salofe

/-!
# Erdős 1052: four to nine prime factors classified, ten or more open

The step is the bounded-exponent statement for unitary perfect numbers with at least four
distinct prime factors, stated with two structural facts as premises that are not needed here. Write the unitary prime-power parts of a
unitary perfect number as `q_1, ..., q_k`; they are pairwise coprime prime powers at least `2`
with `∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification in the line of Subbarao, Warren and Wall; the nine-factor case is part of
  Wall's theorem of 1988): the only unitary perfect number with between four and nine distinct prime factors is
  `87360 = 2 ^ 6 * 3 * 5 * 7 * 13` (four impossible, five gives 87360, six to nine impossible).
  It is a finite statement, proved for each number of parts by a bounded search over sorted
  pairwise coprime solutions of `∏ (1 + q_i) = 2 ∏ q_i`.
* `H2` (the open core): the same bounded statement for unitary perfect numbers with at least ten
  distinct prime factors. It is a restriction of the step, so not stronger. Whether there are
  infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3

/-- The only unitary perfect number with four to nine distinct prime factors is `87360`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → n = 87360

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R4
section

/-!
H1 says that for a unitary perfect number with positive 2-adic valuation a,
the odd number 2^a+1 divides its odd part n/2^a. H2 retains boundedness of
that odd part when n has at least four distinct prime factors. The divisor
bound then bounds 2^a, hence a. The divisibility proof is adapted from the
weed1231 companion on the distinct parent R3.H2.R1.H2.R2.H2; its product
formula lemmas credit adammcarter. All credit is preserved in the proof.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    n / 2 ^ padicValNat 2 n ≤ M
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R4

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R1
section

/-!
H1 reconstructs a positive integer from its canonical prime-power parts:
if every part is at most B, their product is at most B raised to the number
of distinct prime factors. H2 retains uniform bounds on both the number
and size of the odd part's prime-power parts. Main combines them using H1
to obtain a uniform bound for the odd part. These arithmetic boundedness
requirements remain open; the reconstruction inequality is proved here.
-/
-- Credit: @weed1231
-- Reuses weed1231's prime-power reconstruction reduction from PR 65362 on a distinct parent.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1

def H1 : Prop :=
  ∀ n B : ℕ, 0 < n → (∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ B) →
    n ≤ B ^ n.primeFactors.card

def H2 : Prop :=
  ∃ K B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    let m := n / 2 ^ padicValNat 2 n
    m.primeFactors.card ≤ K ∧ ∀ p ∈ m.primeFactors, p ^ m.factorization p ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R3
section

/-!
Erdős 1052, odd part bound for unitary perfect numbers with at least four distinct prime factors.

H1 states the 2-adic valuation lower bound: every unitary perfect number with k distinct prime
factors (k at least 4) is divisible by 2 ^ (k - 2).
H2 states the Subbarao and Warren (1966) exclusion of four distinct prime factors.
H3 retains the remaining open core: boundedness of the odd part for unitary perfect numbers with
at least five distinct prime factors and divisibility by 8.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    2 ^ (n.primeFactors.card - 2) ∣ n

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 4

def H3 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card → 8 ∣ n →
    n / 2 ^ padicValNat 2 n ≤ M
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R3
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R3.H1
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R3.H2
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R3.H2
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R3
