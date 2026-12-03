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

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4
section

/-!
# Odd-part divisibility and two-adic balance for unitary perfect numbers (`Erdos1052.R3.H2.R1.H2.R1.H2.R4`)

`OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1.H2` asks for a uniform upper bound `A` on
`padicValNat 2 n` over all unitary perfect numbers `n` with at least five distinct prime factors.

Separating the prime `p = 2` in the unitary-divisor product identity
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` yields
`(1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 ^ (a + 1) * ordCompl[2] n`
where `a = padicValNat 2 n ≥ 1`. Since `1 + 2 ^ a` is odd and coprime to `2 ^ (a + 1)`:
- `1 + 2 ^ a` divides the odd part `ordCompl[2] n`;
- `2 ^ (a + 1)` divides `∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)`.

This structural decomposition is `H1`. `H2` is the bounded-exponent problem for unitary perfect
numbers with at least five prime factors satisfying these exact 2-adic divisibility constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4

open Finset
open scoped BigOperators

/-- Every unitary perfect number `n` with at least five distinct prime factors is even, has
`1 + 2 ^ (padicValNat 2 n) ∣ ordCompl[2] n`, and satisfies
`2 ^ (padicValNat 2 n + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    1 ≤ padicValNat 2 n ∧
    (1 + 2 ^ padicValNat 2 n) ∣ ordCompl[2] n ∧
    2 ^ (padicValNat 2 n + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)

/-- Bounded 2-adic exponent for unitary perfect numbers with at least five prime factors
carrying the exact odd-part and 2-adic balance divisibilities. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    1 ≤ padicValNat 2 n →
    (1 + 2 ^ padicValNat 2 n) ∣ ordCompl[2] n →
    2 ^ (padicValNat 2 n + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2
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
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1
section

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

def H3 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A)
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H1
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H2
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H2
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1
-- Uses the given Euler-product hypothesis and 7 ≤ n.primeFactors.card to prove unconditionally:
-- (1) 6 ≤ (n.primeFactors.erase 2).card;
-- (2) every odd prime factor contributes at least one factor of 2 to 2 * n, forcing
--     5 ≤ padicValNat 2 n and 32 ∣ n.
-- Splits cleanly into squarefree odd part (H1) vs non-squarefree odd part with an explicit
-- repeated odd prime witness p^2 ∣ n (H2).

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R1

open scoped Classical

private lemma five_le_v2_of_seven_primes {n : ℕ} (hpos : 0 < n) (h2dvd : 2 ∣ n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h7 : 7 ≤ n.primeFactors.card) :
    5 ≤ padicValNat 2 n ∧ 32 ∣ n ∧ 6 ≤ (n.primeFactors.erase 2).card := by
  have hne : n ≠ 0 := by omega
  have h2p : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨h2p⟩
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h2p, h2dvd, hne⟩
  have herase : (n.primeFactors.erase 2).card = n.primeFactors.card - 1 :=
    Finset.card_erase_of_mem h2mem
  have h6 : 6 ≤ (n.primeFactors.erase 2).card := by omega
  have hpow2_dvd : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hpne2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hpodd : Odd p := (hpprime.eq_two_or_odd).resolve_left hpne2 |> Nat.odd_iff.mpr
    have hpowodd : Odd (p ^ n.factorization p) := hpodd.pow
    obtain ⟨k, hk⟩ := hpowodd
    exact ⟨k + 1, by omega⟩
  have hsplit : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
    (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).symm
  have h2_6_dvd_2n : 2 ^ 6 ∣ 2 * n := by
    rw [← hprod, hsplit]
    exact dvd_mul_of_dvd_right ((Nat.pow_dvd_pow 2 h6).trans hpow2_dvd) _
  have h32 : 32 ∣ n := by
    have h25 : 2 * 32 ∣ 2 * n := by simpa using h2_6_dvd_2n
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h25
  have hfac5 : 5 ≤ n.factorization 2 := by
    have h25 : 2 ^ 5 ∣ n := by simpa using h32
    exact (h2p.pow_dvd_iff_le_factorization hne).mp h25
  have hv5 : 5 ≤ padicValNat 2 n := by
    rwa [Nat.factorization_def n h2p] at hfac5
  exact ⟨hv5, h32, h6⟩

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
    7 ≤ n.primeFactors.card → 5 ≤ padicValNat 2 n → 32 ∣ n →
    6 ≤ (n.primeFactors.erase 2).card →
    Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    7 ≤ n.primeFactors.card → 5 ≤ padicValNat 2 n → 32 ∣ n →
    6 ≤ (n.primeFactors.erase 2).card →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∃ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n) →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R3
section

/-!
# The exponent of 2 as the 2-adic budget of the odd components (seven or more prime factors)

Reduces `Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3` (given the product formula for unitary
perfect numbers and the valuation facts for `1 + p ^ e`, a uniform bound on `v₂(n)` for unitary
perfect `n` with at least seven distinct prime factors) to:

1. `H1` (2-adic balance): for every `n > 0` with `∏ (1 + p ^ e) = 2 n` over the prime powers
   `p ^ e` exactly dividing `n`, `v₂(n) + 1 = ∑ v₂(1 + p ^ e)` over the odd ones. This is the
   2-adic valuation of the product formula; the factor `1 + 2 ^ e` is odd.
2. `H2` (the core in the new parameter): the 2-adic budget `∑ v₂(1 + p ^ e)` over the odd prime
   powers exactly dividing a unitary perfect number with at least seven distinct prime factors
   is uniformly bounded.

`main` uses the product-formula premise of the step to apply `H1`, and turns the bound `B` on
the budget into the bound `B` on `v₂(n)`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3

open Finset
open scoped BigOperators

/-- The 2-adic balance of the product formula `∏ (1 + p ^ e) = 2 n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2

/-- The 2-adic budget of the odd components is uniformly bounded (at least seven prime factors). -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R3.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R3

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2 of Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2 with seven or more prime factors: fixed `k` is finite

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least seven distinct prime factors, that is every `n` with `∏ (1 + q) = 2 n` over the prime
powers `q` exactly dividing `n`.

* `H1` (the theorem of Subbarao and Warren, 1966): for every `k` only finitely many unitary
  perfect numbers have exactly `k` distinct prime factors. Reason: the unitary prime-power
  parts `q_1 < ... < q_k` satisfy `∏ (1 + 1 / q_i) = 2`; the smallest part is below `2 ^ k`
  because `2 ≤ (1 + 1 / q_1) ^ k ≤ 1 + (2 ^ k - 1) / q_1`, and for each choice of it the remaining
  `k - 1` parts solve the same kind of equation with a new right-hand side, so induction on
  `k` leaves finitely many tuples, and `n` is the product of its parts.
* `H2` (the open core): the number of distinct prime factors of a unitary perfect number with
  at least seven of them is bounded. It is not stronger than the step: if `2 ^ a` exactly
  divides a unitary perfect number `n`, then each of the odd prime-power parts `q` makes
  `1 + q` even, and these factors divide `2 n`, so `n` has at most `a + 2` distinct prime
  factors; a bound on `a` therefore bounds their number. With `H1` the converse holds, so `H2`
  is the step in the language of prime-factor counts. All five known unitary perfect numbers
  have at most twelve prime factors; whether there are infinitely many is open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2

/-- Subbarao and Warren: finitely many unitary perfect numbers with exactly `k` distinct prime
factors, for every `k`. -/
def H1 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite

/-- The open core: the number of distinct prime factors of unitary perfect numbers with at
least seven of them is bounded. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ K
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1
section

/-!
H1 bounds the number of distinct prime factors of a positive integer by
one plus the number in its odd part. H2 retains the open prime-factor-count
bound for odd parts of unitary perfect numbers with at least seven prime
factors. Main adds one to that bound and applies H1. The number-theoretic
boundedness core remains open; H1 is the elementary support decomposition.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    n.primeFactors.card ≤ (n / 2 ^ padicValNat 2 n).primeFactors.card + 1

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    (n / 2 ^ padicValNat 2 n).primeFactors.card ≤ K
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R2
section

/-!
Every odd prime power p^e contributes at least one factor 2 to 1 + p^e, and the 2-adic valuation of
2n is v2(n) + 1, so a unitary perfect n has at most v2(n) + 1 odd prime factors (H1). The number of prime
factors is therefore bounded once v2(n) is bounded on the unitary perfect numbers with at least seven
prime factors (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.factorization 2 ≤ A
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R2
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R2.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R2

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3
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
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the odd part: seven and eight prime factors excluded, nine or more open

The step asks for a bound `M` on the odd part `n / 2 ^ v_2(n)` of every unitary perfect number
with at least seven distinct prime factors. Write the unitary prime-power parts of a unitary
perfect number as `q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step in the line of Subbarao, Warren and Wall): no unitary perfect
  number has seven or eight distinct prime factors. It is a finite statement: sorted pairwise
  coprime solutions of `∏ (1 + q_i) = 2 ∏ q_i` are enumerated by a bounded search. Two facts
  keep the search small. A prime dividing a chosen part cannot divide `∏ (1 + q_i)` more often
  than it divides `2 ∏ q_i`, because the other parts are coprime to it. And exactly one part
  is even, so it is a power of `2`.
* `H2` (the open core): the same bound on the odd part for unitary perfect numbers with at
  least nine distinct prime factors. It is a restriction of the step, so not stronger. Such a
  bound would give finiteness of these numbers, which is open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1

/-- No unitary perfect number has seven or eight distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 8 → False

/-- The open core: bounded odd part once there are at least nine prime factors. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ≤ n.primeFactors.card →
    n / 2 ^ padicValNat 2 n ≤ M
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H2.R1
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 1052: nine prime factors excluded, ten or more open

The step asks for a bound `M` on the odd part `n / 2 ^ v_2(n)` of every unitary perfect number with at
least nine distinct prime factors. Write the unitary prime-power parts of a unitary perfect
number as `q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step; the nine-factor case is part of Wall's theorem of 1988 that a new
  unitary perfect number has at least nine odd prime-power components): no unitary perfect number has exactly nine distinct prime factors.
  It is a finite statement, proved by a bounded search over sorted pairwise coprime solutions of
  `∏ (1 + q_i) = 2 ∏ q_i`. The search uses that exactly one part is a power of `2`, the count of
  factors `2` on both sides, the fact that the reduced denominator of the running ratio divides
  the product of the remaining parts, and a pivot on a known prime of that denominator.
* `H2` (the open core): the same bound on the odd part for unitary perfect numbers with at least ten distinct prime
  factors. It is a restriction of the step, so not stronger. Whether there are infinitely many
  unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1

/-- No unitary perfect number has exactly nine distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 9

/-- The open core: bounded odd part once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    n / 2 ^ padicValNat 2 n ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H2.R1.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H2.R1.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R1.H2.R1

-- BEGIN Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R2
section

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R2
-- Credit: @Salofe

/-!
# Erdős 1052: seven to nine prime factors excluded, ten or more open

The step asks for a bound `M` on the odd part `n / 2 ^ v_2(n)` of every unitary perfect number
with at least seven distinct prime factors. Write the unitary prime-power parts of a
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

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R2

/-- No unitary perfect number has seven, eight or nine distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → False

/-- The open core: bounded odd part once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    n / 2 ^ padicValNat 2 n ≤ B
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R2
end
-- STEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R2.H1
example : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R2.H1
-- END Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R2
