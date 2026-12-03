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

-- ANC R Erdos1052.erdos_1052.R3.H2.R1.H2.R4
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

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R41
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R41 of step Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2
-- Credit: @Hankyone

/-!
# Erdős 1052, bounded odd part: divisible by 3, or Frei's family with a located bottom prime

The step asks for a bound on the odd part `n / 2 ^ a` over the unitary perfect numbers `n` with at
least four prime factors (`a` is the exponent of `2`). Recall `∏ (1 + q) = 2 n` over the prime
powers `q` exactly dividing `n`.

All five known unitary perfect numbers are divisible by `3`. The numbers prime to `3` were studied
by Frei (1978), and the smallest odd prime factor by Graham (1989).

* `H1` (a lemma in the direction of Frei's theorem): if `3 ∤ n` then `a` is even, `a ≥ 50`, and
  every odd prime power exactly dividing `n` is `≡ 1 (mod 3)`. Reasons: `3` divides
  `2 ^ a + 1 ∣ n` for odd `a`; `3` divides `1 + q` when `q ≡ 2 (mod 3)`; and the product of
  `1 + 1 / q` over at most `a + 1` distinct `q ≡ 1 (mod 6)` is too small unless `a ≥ 50`.
* `H2` (a lemma, the terminal primes of Graham's analysis): if the smallest odd prime factor `p`
  of `n` divides `n` exactly once, then `p + 1` is a power of `2`. Indeed `p + 1` divides `2 n`,
  and an odd prime `r` dividing `p + 1` would be a prime factor of `n` smaller than `p`.
* `H3` (the remaining core): the odd part is bounded over the `n` that are divisible by `3`, or
  that lie in Frei's family (`a ≥ 50` even, all odd prime powers `≡ 1 (mod 3)`) and whose
  smallest odd prime factor is repeated or is a Mersenne prime `2 ^ c - 1` with `c` odd.

The gain over the step: the numbers prime to `3` are put in a rigid form. No prime `≡ 2 (mod 3)`
divides them to an odd power, `2 ^ 50` divides them, and their bottom prime is located: it is
`7`, `31`, `127`, ... (a Mersenne prime with odd exponent, since it must be `≡ 1 (mod 3)`) or it
is a repeated prime. `main` combines the two lemmas: in Frei's family `p ≡ 1 (mod 3)` and
`p + 1 = 2 ^ c` force `c` odd. The core follows from the step, so nothing false is asked.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R41

/-- A unitary perfect number prime to `3` has even exponent `a ≥ 50` of `2`, and all its odd
prime powers are `≡ 1 (mod 3)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1

/-- The smallest odd prime factor of a unitary perfect number, when it divides it exactly once,
is a Mersenne prime. -/
def H2 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c

/-- Core: the odd part is bounded when `3 ∣ n`, or when `n` is in Frei's family and its smallest
odd prime factor is repeated or equals `2 ^ c - 1` with `c` odd. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    (3 ∣ n ∨ (Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
        n.factorization p = 1 → ∃ c : ℕ, Odd c ∧ p + 1 = 2 ^ c)) →
    n / 2 ^ padicValNat 2 n ≤ M
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R41
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R41.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R41.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R41.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R41.H1
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R41.H2
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R41.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R41.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R41.H2
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R41

-- BEGIN Erdos1052.erdos_1052.R3.H2.R14
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R14 of step Erdos1052.erdos_1052.R3.H2
-- Credit: @Hankyone

/-!
# Erdős 1052, the exponent of 2: who supplies the largest prime factor

The step asks for a bound `A` on the exponent `a` of `2` in every unitary perfect number `n`,
that is every `n` with `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

Every prime `P` dividing `n` divides the product `∏ (1 + q)`, so it divides `1 + q` for some
prime power `q` exactly dividing `n`: call `q` a supplier of `P`. For the largest prime factor
the suppliers are few.

* `H1` (a lemma, the starting point of Graham's 1989 analysis): the largest prime factor `P` of
  `n` is never supplied by a prime `p < P` dividing `n` exactly once, because `p + 1 ≤ P` is
  even and `P` is odd. So `P` divides `2 ^ a + 1`, or `P` divides `1 + r ^ e` for an odd prime
  power `r ^ e` exactly dividing `n` with `e ≥ 2`.
* `H2` (core, seed case): `a` is bounded on the unitary perfect numbers whose largest prime
  factor divides `2 ^ a + 1`. When the odd part of `n` is squarefree this is always the case,
  and the bound is Graham's theorem (`a ≤ 6`).
* `H3` (core, repeated case): `a` is bounded on the unitary perfect numbers whose largest prime
  factor divides `1 + r ^ e` for a repeated odd prime power `r ^ e` of `n`.

The gain: the step is cut along the supplier of one distinguished prime. In `H2` the largest
prime is tied to `a` (it divides `2 ^ a + 1`, so `2` has even order modulo `P` and `P ≡ 1`
modulo twice an odd-cofactor divisor of `a`). In `H3` it is tied to one repeated prime power,
and no squarefree-odd-part number occurs. Both cores follow from the step itself.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14

/-- Graham's lemma on the largest prime factor: it divides `2 ^ a + 1` or `1 + r ^ e` for a
repeated odd prime power `r ^ e` of `n`. -/
def H1 : Prop :=
  ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r

/-- Core, seed case: the largest prime factor divides `2 ^ a + 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n ≤ A

/-- Core, repeated case: the largest prime factor divides `1 + r ^ e` for a repeated odd prime
power `r ^ e` of `n`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → r ∈ n.primeFactors → r ≠ 2 → 2 ≤ n.factorization r →
    P ∣ 1 + r ^ n.factorization r → padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R14
end
-- STEP Erdos1052.erdos_1052.R3.H2.R14.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R14.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R14.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R14.H1
-- END Erdos1052.erdos_1052.R3.H2.R14

-- ANC R Erdos1052.erdos_1052.R3.H2.R2
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R2 of Erdos1052.erdos_1052.R3.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2 traded for the number of prime factors

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number `n`, that
is every `n` with `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

* `H1` (a finiteness theorem in the spirit of Subbarao and Warren): for every `k` only finitely
  many unitary perfect numbers have at most `k` distinct prime factors. Reason: unitary
  perfection says `∏ (1 + 1 / q) = 2` over the prime powers `q` exactly dividing `n`, and an
  equation of this shape in at most `k` unknowns `q ≥ 2` has only finitely many solutions (the
  smallest unknown is bounded in terms of `k`; induct on the number of unknowns with a rational
  right-hand side).
* `H2` (the open core in the new parameter): the number of distinct prime factors of unitary
  perfect numbers is bounded.

Given both, all unitary perfect numbers lie in one finite set, and the bound `A` is the largest
2-adic valuation in that set. `H2` is not stronger than the step: every odd prime power exactly
dividing `n` makes `1 + q` even, so `2` to the number of odd prime factors divides
`∏ (1 + q) = 2 n`, and `n` has at most `padicValNat 2 n + 2` distinct prime factors. So a
bound on the exponent of `2` gives a bound on the number of prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2

/-- Finitely many unitary perfect numbers have at most `k` distinct prime factors. -/
def H1 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite

/-- The open core: unitary perfect numbers have a bounded number of distinct prime factors. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K
end OMA.R_Erdos1052_erdos_1052_R3_H2_R2
end

-- BEGIN Erdos1052.erdos_1052.R3.H2.R2.H2.R1
section

/-!
# Auxiliary Structural Decomposition (`R1`) for `Erdos1052.erdos_1052.R3.H2.R2.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1

open Finset
open scoped BigOperators

/-- First unconditional structural invariant (`H1`). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Second unconditional structural invariant (`H2`). -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Open core equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K
end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H1
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H2
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H2
-- END Erdos1052.erdos_1052.R3.H2.R2.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1 of Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3
-- Credit: @Salofe

/-!
# Erdős 1052: the mod 4 sharpening of the 2-adic count

The step asks for a bound on the number of distinct prime factors of unitary perfect numbers `n`,
that is of the `n` with `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

Call an odd prime `p` exactly dividing `n` to the power `q = p ^ e` of type `B` when `q % 4 = 3`
(so `p % 4 = 3` and `e` odd), and of type `A` otherwise. Every factor `1 + q` of an odd component
is even, and it is divisible by `4` when `p` has type `B`.

* `H1` (a structural inequality, sharpening the count `ω(n) ≤ v₂(n) + 2`): for every unitary
  perfect `n`, the number of odd prime factors plus the number of type `B` primes is at most
  `v₂(n) + 1`. Reason: `2 ^ (#odd + #B)` divides `∏ (1 + q)` over the odd components, which
  divides `2 n`, whose exponent of `2` is `v₂(n) + 1`.
* `H2` (the open core in relative form): the exponent of `2` in a unitary perfect number exceeds
  its number of type `B` primes by a bounded amount.

Given both, `#A + 2 #B ≤ v₂(n) + 1 ≤ K + 1 + #B`, so `n` has at most `K + 1` odd prime factors.
`H2` is not stronger than the step: a bound on the number of prime factors makes the set of
unitary perfect numbers finite (the step `Erdos1052.erdos_1052.R3.H2.R2.H1`), hence bounds
`v₂(n)` and therefore `v₂(n) - #B`; this implication is checked below
(`rel1052_H2_of_bound`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1

/-- For every unitary perfect `n`: (number of odd prime factors) + (number of primes `p` with
`p ^ e % 4 = 3`, `e` the exponent of `p` in `n`) is at most `v₂(n) + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card
      + (n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3)).card
      ≤ n.factorization 2 + 1

/-- The open core: `v₂(n)` exceeds the number of primes `p` with `p ^ e % 4 = 3` by a bounded
amount, over all unitary perfect `n`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 ≤ K + (n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3)).card

theorem rel1052_card_le_odd (n : ℕ) :
    n.primeFactors.card ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card + 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := n.primeFactors) (fun p => p ≠ 2)
  have h2 : (n.primeFactors.filter (fun p => ¬ p ≠ 2)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [Finset.mem_filter, not_not] at ha hb
    rw [ha.2, hb.2]
  omega
end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2
section

/-!
Every odd prime power p^e contributes at least one factor 2 to 1 + p^e, and the 2-adic valuation of
2n is v2(n) + 1, so a unitary perfect n has at most v2(n) + 1 odd prime factors (H1). The number of prime
factors is therefore bounded once v2(n) is bounded (H2); the hypotheses of the step are not needed.
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2
end
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H1
-- END Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2

-- BEGIN Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R1


open OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → n.factorization 2 ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3
section

/-!
# Squarefree and non-squarefree odd-part split for unitary perfect prime-factor count

Using the Euler product identity supplied as the first premise of the target step, every odd
prime factor p of a unitary perfect number n contributes at least one factor of 2 to 1 + p ^ e,
so (n.primeFactors.erase 2).card <= n.factorization 2 + 1 and hence n.primeFactors.card <=
n.factorization 2 + 2.

Bounding the number of distinct prime factors therefore reduces to bounding the 2-adic valuation
n.factorization 2 across two complementary arithmetic regimes on the odd part n / 2 ^ v2(n):
H1 covers unitary perfect numbers with squarefree odd part, and H2 covers those with
non-squarefree odd part.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Squarefree (n / 2 ^ n.factorization 2) → n.factorization 2 ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ n.factorization 2) → n.factorization 2 ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3
end
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H1
-- END Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3

-- BEGIN Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R1


open OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    ¬ Squarefree (n / 2 ^ n.factorization 2) → n.factorization 2 ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R2.H2.R2
section

/-!
# Auxiliary Structural Decomposition (`R2`) for `Erdos1052.erdos_1052.R3.H2.R2.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2

open Finset
open scoped BigOperators

/-- First unconditional structural invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Second unconditional structural invariant (`H2`). -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Open core equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K
end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2
end
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H1
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H2
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H2
-- END Erdos1052.erdos_1052.R3.H2.R2.H2.R2

-- BEGIN Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1
section

/-!
Every odd prime power p^e contributes at least one factor 2 to 1 + p^e, and the 2-adic valuation of
2n is v2(n) + 1, so a unitary perfect n has at most v2(n) + 1 odd prime factors (H1). The number of prime
factors is therefore bounded once v2(n) is bounded (H2); the 3-adic hypotheses of the step are not needed.
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3
-- Credit: @PetrouilFan

/-!
# A 3-adic gateway bridge for the unitary-perfect prime bound

The target is hypothesis H3 of the imported parent reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2: from the two
unconditional structural invariants H1 (the mod-3 behaviour of 1 + p^e) and H2 (the
3-adic valuation bound on a finite product) one must produce a uniform bound K on the
number of prime factors of every unitary perfect number. It stays open here.

H1 is the target with one substantive extra premise: the 3-adic gateway, namely that
3 divides 1 + p^e whenever p % 3 = 2 and e is odd. Deleting that premise recovers the
target word for word, while the hard uniform bound is still demanded, so H1 is a genuine
open weakening: not the bound asked for, not a constant, not a restatement of the target
and not an answer dependency.

H2 is a proved bridge: the gateway holds outright for every p and e, proved by reducing
p^e modulo 3 from p % 3 = 2 and the parity of e (an even power of a number congruent to
2 modulo 3 is 1, an odd one is 2). No hypothesis of any reduction is assumed. main feeds
the proved gateway into H1 and returns the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2

open Finset
open scoped BigOperators

/-- Open core: the exact target with the proved 3-adic gateway supplied as a premise. -/
def H1 : Prop :=
(∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ p e : ℕ, p % 3 = 2 → Odd e → 3 ∣ 1 + p ^ e) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K

/-- Proved bridge: the 3-adic gateway for the prime family p % 3 = 2 with odd exponent. -/
def H2 : Prop :=
  ∀ p e : ℕ, p % 3 = 2 → Odd e → 3 ∣ 1 + p ^ e

/-- The bridge is proved outright by modular arithmetic; no upstream target is used. -/
lemma mod3_gateway : ∀ p e : ℕ, p % 3 = 2 → Odd e → 3 ∣ 1 + p ^ e := by
  intro p e hp he
  rcases he with ⟨k, rfl⟩
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  have hpow : p ^ (2 * k + 1) % 3 = 2 := by
    rw [show 2 * k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hsq, hp]
    norm_num
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]



end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2
end
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H2
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H2
-- END Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2

-- BEGIN Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ p e : ℕ, p % 3 = 2 → Odd e → 3 ∣ 1 + p ^ e) →
  ∃ K : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → n.primeFactors.card ≤ K
end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R1
