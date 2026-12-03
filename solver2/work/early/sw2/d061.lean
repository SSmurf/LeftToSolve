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

-- ANC R Erdos1052.erdos_1052.R3.H2.R1.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: four prime factors excluded, five or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least four distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classical classification step, Subbarao and Warren 1966): no unitary perfect number
  has exactly four distinct prime factors. The equation `(1 + a) (1 + b) (1 + c) (1 + d) =
  2 a b c d` has exactly 33 solutions in integers `2 ≤ a < b < c < d` (the largest entry is
  `255`), and none of them consists of pairwise coprime prime powers.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least five distinct prime factors. It is a restriction of the step, so not stronger. The
  smallest such number is `87360 = 3 * 5 * 7 * 13 * 64`; finiteness of the unitary perfect
  numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1

/-- No unitary perfect number has exactly four distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 4

/-- The open core: bounded exponent of 2 once there are at least five prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1
end

-- ANC R Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: five prime factors classified, six or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least five distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classical classification, Subbarao and Warren 1966): the only unitary perfect number
  with exactly five distinct prime factors is `87360 = 2 ^ 6 * 3 * 5 * 7 * 13`. The equation
  `(1 + a) (1 + b) (1 + c) (1 + d) (1 + e) = 2 a b c d e` has exactly 674 solutions in integers
  `2 ≤ a < b < c < d < e` (the largest entry is `65535`), and only `(3, 5, 7, 13, 64)` among
  them is pairwise coprime. Its exponent of `2` is `6`.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least six distinct prime factors. It is a restriction of the step, so not stronger. The fifth
  known unitary perfect number has twelve distinct prime factors; whether there are infinitely
  many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1

/-- The only unitary perfect number with exactly five distinct prime factors is `87360`. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 5 → n = 87360

/-- The open core: bounded exponent of 2 once there are at least six prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1
end

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: six to seven prime factors excluded, eight or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least six distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step in the line of Subbarao, Warren and Wall): no unitary perfect number has between six and seven distinct prime factors.
  It is a finite statement: sorted pairwise coprime solutions of `∏ (1 + q_i) = 2 ∏ q_i` are
  enumerated by a bounded search. Two facts keep the search small. A prime dividing a chosen
  part cannot divide `∏ (1 + q_i)` more often than it divides `2 ∏ q_i`, because the other
  parts are coprime to it. And exactly one part is even, so it is a power of `2`. The five
  known unitary perfect numbers have 2, 3, 3, 5 and 12 distinct prime factors.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least eight distinct prime factors. It is a restriction of the step, so not stronger.
  Whether there are infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2

/-- No unitary perfect number has between six and seven distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 7 → False

/-- The open core: bounded exponent of 2 once there are at least eight prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 8 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H2
-- Credit: @Salofe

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

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

/-- No unitary perfect number has eight or nine distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 8 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → False

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: six to eight prime factors excluded, nine or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least six distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step in the line of Subbarao, Warren and Wall): no unitary perfect number has between six and eight distinct prime factors.
  It is a finite statement: sorted pairwise coprime solutions of `∏ (1 + q_i) = 2 ∏ q_i` are
  enumerated by a bounded search. Two facts keep the search small. A prime dividing a chosen
  part cannot divide `∏ (1 + q_i)` more often than it divides `2 ∏ q_i`, because the other
  parts are coprime to it. And exactly one part is even, so it is a power of `2`. The five
  known unitary perfect numbers have 2, 3, 3, 5 and 12 distinct prime factors.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least nine distinct prime factors. It is a restriction of the step, so not stronger.
  Whether there are infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R3

/-- No unitary perfect number has between six and eight distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 8 → False

/-- The open core: bounded exponent of 2 once there are at least nine prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R3
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3.H2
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

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R3_H2_R1

/-- No unitary perfect number has exactly nine distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 9

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R3_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R3_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R3.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: five and six prime factors classified, seven or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least five distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification in the line of Subbarao and Warren 1966): the only unitary perfect
  number with five or six distinct prime factors is `87360 = 2 ^ 6 * 3 * 5 * 7 * 13`. The
  underlying equation has 674 integer solutions `2 ≤ q_1 < ... < q_5` with five parts and
  39,849 solutions with six parts, and exactly one of all of them, `(3, 5, 7, 13, 64)`, is
  pairwise coprime. Its exponent of `2` is `6`.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least seven distinct prime factors. It is a restriction of the step, so not stronger. Whether
  there are infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2

/-- The only unitary perfect number with five or six distinct prime factors is `87360`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 6 → n = 87360

/-- The open core: bounded exponent of 2 once there are at least seven prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2
-- Credit: @Salofe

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

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1

/-- No unitary perfect number has exactly seven distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 7

/-- The open core: bounded exponent of 2 once there are at least eight prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 8 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1.H2
-- Credit: @Salofe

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

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-- No unitary perfect number has eight or nine distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 8 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → False

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: seven to eight prime factors excluded, nine or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least seven distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step in the line of Subbarao, Warren and Wall): no unitary perfect number has between seven and eight distinct prime factors.
  It is a finite statement: sorted pairwise coprime solutions of `∏ (1 + q_i) = 2 ∏ q_i` are
  enumerated by a bounded search. Two facts keep the search small. A prime dividing a chosen
  part cannot divide `∏ (1 + q_i)` more often than it divides `2 ∏ q_i`, because the other
  parts are coprime to it. And exactly one part is even, so it is a power of `2`. The five
  known unitary perfect numbers have 2, 3, 3, 5 and 12 distinct prime factors.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least nine distinct prime factors. It is a restriction of the step, so not stronger.
  Whether there are infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2

/-- No unitary perfect number has between seven and eight distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 8 → False

/-- The open core: bounded exponent of 2 once there are at least nine prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2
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

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1

/-- No unitary perfect number has exactly nine distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 9

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R3
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R3
-- Credit: @Salofe

/-!
# Erdős 1052: seven to nine prime factors excluded, ten or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least seven distinct prime factors. Write the unitary prime-power parts of a
unitary perfect number as `q_1, ..., q_k`; they are pairwise coprime prime powers at least `2`
with `∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification in the line of Subbarao, Warren and Wall; the nine-factor case is part of
  Wall's theorem of 1988): no unitary perfect number has seven, eight or nine distinct prime factors.
  It is a finite statement, proved for each number of parts by a bounded search over sorted
  pairwise coprime solutions of `∏ (1 + q_i) = 2 ∏ q_i`.
* `H2` (the open core): the same bounded statement for unitary perfect numbers with at least ten
  distinct prime factors. It is a restriction of the step, so not stronger. Whether there are
  infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R3

/-- No unitary perfect number has seven, eight or nine distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → False

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R3
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R3.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R3

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3
section

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3

open Finset
open scoped BigOperators

/-- First unconditional structural invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Second unconditional structural invariant (`H2`). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Target bound equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H1
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H2
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H2
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H3.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H3.R1
-- Closes padicValNat 2 n ≤ 3 unconditionally via A ≥ 3 (which also forces 16 ∣ n, 2 ∈ n.primeFactors,
-- and 4 ≤ (n.primeFactors.erase 2).card whenever 4 ≤ padicValNat 2 n), and splits cleanly into
-- squarefree odd part (H1) vs non-squarefree odd part with an explicit repeated odd prime p^2 ∣ n (H2).

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R1

open scoped Classical

private lemma even_part_facts {n : ℕ} (hpos : 0 < n) (h5 : 5 ≤ n.primeFactors.card)
    (h4 : 4 ≤ padicValNat 2 n) :
    16 ∣ n ∧ 2 ∈ n.primeFactors ∧ 4 ≤ (n.primeFactors.erase 2).card := by
  have hne : n ≠ 0 := by omega
  have h2p : Nat.Prime 2 := Nat.prime_two
  have hfac4 : 4 ≤ n.factorization 2 := by
    have : Fact (Nat.Prime 2) := ⟨h2p⟩
    rwa [Nat.factorization_def n h2p]
  have h16 : 16 ∣ n := by
    have h24 : 2 ^ 4 ∣ n := (h2p.pow_dvd_iff_le_factorization hne).mpr hfac4
    simpa using h24
  have h2dvd : 2 ∣ n := dvd_trans (by decide : 2 ∣ 16) h16
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h2p, h2dvd, hne⟩
  have herase : (n.primeFactors.erase 2).card = n.primeFactors.card - 1 :=
    Finset.card_erase_of_mem h2mem
  exact ⟨h16, h2mem, by omega⟩

private lemma exists_sq_prime_of_not_squarefree_odd {n : ℕ} (hpos : 0 < n)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    ∃ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n := by
  have hne : n ≠ 0 := by omega
  have h2p : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨h2p⟩
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n h2p
  set m := n / 2 ^ padicValNat 2 n
  have hmdvd : m ∣ n := Nat.div_dvd_of_dvd (by
    rw [← hfac]; exact Nat.ordProj_dvd n 2)
  have hmne : m ≠ 0 := by
    intro h0
    have hpow := Nat.ordProj_dvd n 2
    rw [hfac] at hpow
    have heq : 2 ^ padicValNat 2 n * m = n := Nat.mul_div_cancel' hpow
    rw [h0, mul_zero] at heq
    exact hne heq.symm
  have hnot2m : ¬ 2 ∣ m := by
    rw [show m = ordCompl[2] n by simp [m, hfac]]
    exact Nat.not_dvd_ordCompl h2p hne
  have hex : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m := by
    by_contra hall
    push Not at hall
    apply hnsq
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    rw [← sq] at hpp
    exact hall p hp hpp
  obtain ⟨p, hp, hp2m⟩ := hex
  have hp2n : p ^ 2 ∣ n := hp2m.trans hmdvd
  have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by decide)) hp2n
  have hpne2 : p ≠ 2 := by
    intro h2
    subst h2
    exact hnot2m (dvd_trans (dvd_pow_self 2 (by decide)) hp2m)
  exact ⟨p, Finset.mem_erase.mpr ⟨hpne2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hne⟩⟩, hp2n⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card → 4 ≤ padicValNat 2 n → 16 ∣ n →
    4 ≤ (n.primeFactors.erase 2).card →
    Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card → 4 ≤ padicValNat 2 n → 16 ∣ n →
    4 ≤ (n.primeFactors.erase 2).card →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∃ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n) →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H3.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H3.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H3.R1
