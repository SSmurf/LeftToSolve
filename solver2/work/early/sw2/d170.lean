import Mathlib
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.SetTheory.Cardinal.NatCard
set_option maxHeartbeats 40000

-- ANC S oeis-a004277
section

/-!
# OEIS A004277: 1 together with positive even numbers.

Source: https://oeis.org/A004277
Credit: @unserus

The OEIS entry states: "Conjecturally, the differences of two consecutive primes
(without repetition)." That is, the distinct values of `prime(n+1) - prime(n)`,
listed in increasing order, are exactly the terms of A004277: `1, 2, 4, 6, 8, ...`.
Since A004277 is strictly increasing, this is the set equality stated below.
The value `1` comes from the gap `3 - 2`; the content of the conjecture is that every
positive even number occurs as a gap between consecutive primes.
-/

namespace OMA.S_oeis_a004277

/-- The terms of A004277, as a set: `1` together with the positive even numbers. -/
def a004277Set : Set ℕ := {1} ∪ {n : ℕ | 0 < n ∧ Even n}

/-- The difference of two consecutive primes, `prime(n+1) - prime(n)`, with the first prime
(`2`) at index zero. -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

/-- The differences of two consecutive primes, without repetition, are exactly the terms of
A004277. -/
theorem main : Set.range primeGap = a004277Set := by
  sorry

end OMA.S_oeis_a004277


end

-- BEGIN oeis-a004277.R1
section

-- Reduction oeis-a004277.R1 of A004277: the prime gaps are exactly 1 and the positive even numbers.
-- Credit: @PieLord757
-- Proved here: every gap is 1 (between 2 and 3) or a positive even number (two odd primes), and
-- the gap 1 occurs. What remains is that every positive even number occurs as a gap between
-- consecutive primes: H1 for gaps up to 100, H2 for gaps above 100.

namespace OMA.R_oeis_a004277_R1

open OMA.S_oeis_a004277

/-- Every positive even number up to 100 is a gap between consecutive primes. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → Even k → k ≤ 100 → ∃ n : ℕ, primeGap n = k

/-- Every even number above 100 is a gap between consecutive primes. -/
def H2 : Prop := ∀ k : ℕ, 100 < k → Even k → ∃ n : ℕ, primeGap n = k

lemma nth_odd (m : ℕ) : Odd (Nat.nth Nat.Prime (m + 1)) := by
  have hp := Nat.prime_nth_prime (m + 1)
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (m + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  rcases hp.eq_two_or_odd' with h | h
  · omega
  · exact h
end OMA.R_oeis_a004277_R1
end
-- STEP oeis-a004277.R1.H1
example : OMA.R_oeis_a004277_R1.H1 := by
  unfold OMA.R_oeis_a004277_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004277.R1.H1
-- END oeis-a004277.R1

-- ANC S oeis-a004432
section

/-!
# A004432: Numbers that are the sum of 3 distinct nonzero squares.

Source: https://oeis.org/A004432
Credit: @ShoQo

Conjecture (Jeffrey Shallit, Jan 15 2017): a number n is a sum of 3 squares, but not a sum of
3 distinct nonzero squares, if and only if it is of the form 4^j*s, where j >= 0 and s in
{1, 2, 3, 5, 6, 9, 10, 11, 13, 17, 18, 19, 22, 25, 27, 33, 34, 37, 43, 51, 57, 58, 67, 73, 82,
85, 97, 99, 102, 123, 130, 163, 177, 187, 193, 267, 627, 697}.

Formalization notes:
* "Sum of 3 squares" allows zero squares (A000378); "sum of 3 distinct nonzero squares" is
  membership in this sequence, A004432.
* The source's parenthetical "(i.e., is in A004432 but not A000408)" does not match its own
  sentence (A000408 is the sums of 3 nonzero squares), so we follow the sentence itself, which
  is the version that agrees with the data: checked for all 1 <= n <= 200000.
* `n` ranges over positive integers: `n = 0` is a sum of three squares but not of the form
  `4^j * s` with `s` in the list, so the sentence is about positive numbers.
-/

namespace OMA.S_oeis_a004432

/-- `n` is a sum of three squares of natural numbers (zeros allowed). -/
def IsSumOfThreeSquares (n : ℕ) : Prop :=
  ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- `n` is a sum of three distinct nonzero squares (membership in A004432). -/
def IsSumOfThreeDistinctNonzeroSquares (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n = a ^ 2 + b ^ 2 + c ^ 2

/-- Shallit's finite list of exceptional cores. -/
def exceptions : Finset ℕ :=
  {1, 2, 3, 5, 6, 9, 10, 11, 13, 17, 18, 19, 22, 25, 27, 33, 34, 37, 43, 51, 57, 58, 67, 73, 82,
    85, 97, 99, 102, 123, 130, 163, 177, 187, 193, 267, 627, 697}

theorem main :
    ∀ n : ℕ, 0 < n →
      ((IsSumOfThreeSquares n ∧ ¬ IsSumOfThreeDistinctNonzeroSquares n) ↔
        ∃ j s : ℕ, s ∈ exceptions ∧ n = 4 ^ j * s) := by
  sorry

end OMA.S_oeis_a004432


end

-- BEGIN oeis-a004432.R1
section

/-!
Any three-square representation of a multiple of four uses three even
coordinates. Descend to a core that is odd or is two modulo four.
For every listed core, verify a representation and rule out distinct positive coordinates.
-/

namespace OMA.R_oeis_a004432_R1

open OMA.S_oeis_a004432

/-- Odd exceptional cores must belong to the stated list. -/
def H1 : Prop :=
  ∀ s : ℕ, s % 2 = 1 → IsSumOfThreeSquares s →
    ¬ IsSumOfThreeDistinctNonzeroSquares s → s ∈ exceptions

/-- Exceptional cores which are two modulo four must belong to the stated list. -/
def H2 : Prop :=
  ∀ s : ℕ, s % 4 = 2 → IsSumOfThreeSquares s →
    ¬ IsSumOfThreeDistinctNonzeroSquares s → s ∈ exceptions

section Proof

private theorem halve {n a b c : ℕ} (he : 4 * n = a ^ 2 + b ^ 2 + c ^ 2) :
    a = 2 * (a / 2) ∧ b = 2 * (b / 2) ∧ c = 2 * (c / 2) ∧
      n = (a / 2) ^ 2 + (b / 2) ^ 2 + (c / 2) ^ 2 := by
  have table : ∀ a b c : Fin 4,
      (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 4 = 0 →
        a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 := by decide
  have hm := (((Nat.mod_modEq a 4).pow 2).add ((Nat.mod_modEq b 4).pow 2)).add
    ((Nat.mod_modEq c 4).pow 2)
  change _ % 4 = (a ^ 2 + b ^ 2 + c ^ 2) % 4 at hm
  rw [← he, Nat.mul_mod_right] at hm
  obtain ⟨ha, hb, hc⟩ := table ⟨a % 4, Nat.mod_lt _ (by decide)⟩
    ⟨b % 4, Nat.mod_lt _ (by decide)⟩ ⟨c % 4, Nat.mod_lt _ (by decide)⟩ hm
  change a % 4 % 2 = 0 at ha
  change b % 4 % 2 = 0 at hb
  change c % 4 % 2 = 0 at hc
  have ea : a = 2 * (a / 2) := by omega
  have eb : b = 2 * (b / 2) := by omega
  have ec : c = 2 * (c / 2) := by omega
  refine ⟨ea, eb, ec, (Nat.mul_left_cancel_iff (by decide : 0 < 4)).mp ?_⟩
  calc
    4 * n = a ^ 2 + b ^ 2 + c ^ 2 := he
    _ = 4 * ((a / 2) ^ 2 + (b / 2) ^ 2 + (c / 2) ^ 2) := by
      conv_lhs => rw [ea, eb, ec]
      ring

private theorem scale (n : ℕ) :
    (IsSumOfThreeSquares (4 * n) ∧ ¬ IsSumOfThreeDistinctNonzeroSquares (4 * n)) ↔
      (IsSumOfThreeSquares n ∧ ¬ IsSumOfThreeDistinctNonzeroSquares n) := by
  constructor
  · rintro ⟨⟨a, b, c, he⟩, h⟩
    exact ⟨⟨a / 2, b / 2, c / 2, (halve he).2.2.2⟩, by
      rintro ⟨x, y, z, hx, hy, hz, e⟩
      exact h ⟨2*x, 2*y, 2*z, by omega, by omega, by omega, by rw [e]; ring⟩⟩
  · rintro ⟨⟨a, b, c, he⟩, h⟩
    refine ⟨⟨2*a, 2*b, 2*c, by rw [he]; ring⟩, ?_⟩
    rintro ⟨x, y, z, hx, hy, hz, e⟩
    obtain ⟨ex, ey, ez, eh⟩ := halve e
    exact h ⟨x / 2, y / 2, z / 2, by omega, by omega, by omega, eh⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
private theorem finite_nonrepresentation :
    ∀ a b c : Fin 27, 0 < a.val → a.val < b.val → b.val < c.val →
      a.val ^ 2 + b.val ^ 2 + c.val ^ 2 ∉ exceptions := by
  decide +kernel

private theorem listed_core {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares s ∧ ¬ IsSumOfThreeDistinctNonzeroSquares s := by
  have hbound : s ≤ 697 := by
    have h : ∀ s ∈ exceptions, s ≤ 697 := by
      intro s hs
      fin_cases hs <;> decide
    exact h s hs
  constructor
  · fin_cases hs
    all_goals first
    | exact ⟨0, 0, 1, by decide⟩
    | exact ⟨0, 1, 1, by decide⟩
    | exact ⟨1, 1, 1, by decide⟩
    | exact ⟨0, 1, 2, by decide⟩
    | exact ⟨1, 1, 2, by decide⟩
    | exact ⟨0, 0, 3, by decide⟩
    | exact ⟨0, 1, 3, by decide⟩
    | exact ⟨1, 1, 3, by decide⟩
    | exact ⟨0, 2, 3, by decide⟩
    | exact ⟨0, 1, 4, by decide⟩
    | exact ⟨0, 3, 3, by decide⟩
    | exact ⟨1, 3, 3, by decide⟩
    | exact ⟨2, 3, 3, by decide⟩
    | exact ⟨0, 0, 5, by decide⟩
    | exact ⟨1, 1, 5, by decide⟩
    | exact ⟨1, 4, 4, by decide⟩
    | exact ⟨0, 3, 5, by decide⟩
    | exact ⟨0, 1, 6, by decide⟩
    | exact ⟨3, 3, 5, by decide⟩
    | exact ⟨1, 1, 7, by decide⟩
    | exact ⟨2, 2, 7, by decide⟩
    | exact ⟨0, 3, 7, by decide⟩
    | exact ⟨3, 3, 7, by decide⟩
    | exact ⟨0, 3, 8, by decide⟩
    | exact ⟨0, 1, 9, by decide⟩
    | exact ⟨0, 2, 9, by decide⟩
    | exact ⟨0, 4, 9, by decide⟩
    | exact ⟨1, 7, 7, by decide⟩
    | exact ⟨1, 1, 10, by decide⟩
    | exact ⟨1, 1, 11, by decide⟩
    | exact ⟨0, 3, 11, by decide⟩
    | exact ⟨1, 9, 9, by decide⟩
    | exact ⟨2, 2, 13, by decide⟩
    | exact ⟨3, 3, 13, by decide⟩
    | exact ⟨0, 7, 12, by decide⟩
    | exact ⟨5, 11, 11, by decide⟩
    | exact ⟨1, 1, 25, by decide⟩
    | exact ⟨0, 11, 24, by decide⟩
  · rintro ⟨a, b, c, ha, hab, hbc, he⟩
    have hc : c < 27 := by
      by_contra! h
      have hh : 27 ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left h 2
      omega
    exact finite_nonrepresentation ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hc⟩
      ha hab hbc (he ▸ hs)

private theorem listed_scale (i : ℕ) {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares (4 ^ i * s) ∧
      ¬ IsSumOfThreeDistinctNonzeroSquares (4 ^ i * s) := by
  induction i with
  | zero => simpa using listed_core hs
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact (scale _).2 ih
end Proof
end OMA.R_oeis_a004432_R1
end
-- STEP oeis-a004432.R1.H2
example : OMA.R_oeis_a004432_R1.H2 := by
  unfold OMA.R_oeis_a004432_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004432.R1.H2
-- END oeis-a004432.R1

-- BEGIN oeis-a004432.R2
section

-- Credit: @MattGaiser

namespace OMA.R_oeis_a004432_R2

open OMA.S_oeis_a004432

/-- Descent for positive cores that are not divisible by four. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → IsSumOfThreeSquares n → ¬ IsSumOfThreeDistinctNonzeroSquares n →
    n ∈ exceptions ∨ ∃ s k : ℕ, n = k ^ 2 * s ∧ 2 ^ 30 ≤ s ∧ Squarefree s ∧
      IsSumOfThreeSquares s ∧ ¬ IsSumOfThreeDistinctNonzeroSquares s

/-- The determinant and prime estimates confine a large squarefree exception
to a finite interval and constrain its odd prime factors and splitting primes. -/
def H2 : Prop :=
  ∀ s : ℕ, 2 ^ 30 ≤ s → Squarefree s → IsSumOfThreeSquares s → ¬ IsSumOfThreeDistinctNonzeroSquares s →
    s < 2 ^ 39 ∧ s < 2 ^ (22 + 2 * (s.primeFactors.erase 2).card) ∧
    (∃ f : Bool, ∀ p ∈ s.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = (if f then 3 else 5)) ∧
    ¬ (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (s : ZMod p) = 0)

/-- Finite factor sieve for the odd prime residues 1 and 5 modulo 8. -/
def H3 : Prop :=
  ∀ s : ℕ, 2 ^ 30 ≤ s → s < 2 ^ 39 →
    (∀ p ∈ s.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 5) →
    2 ^ (22 + 2 * (s.primeFactors.erase 2).card) ≤ s ∨
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (s : ZMod p) = 0

/-- Finite factor sieve for the odd prime residues 1 and 3 modulo 8. -/
def H4 : Prop :=
  ∀ s : ℕ, 2 ^ 30 ≤ s → s < 2 ^ 39 →
    (∀ p ∈ s.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 3) →
    2 ^ (22 + 2 * (s.primeFactors.erase 2).card) ≤ s ∨
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (s : ZMod p) = 0

section Proof

private theorem square_mod_four (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have h := Nat.mod_lt a (by decide : 0 < 4)
  have hs : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := by simp [Nat.pow_mod]
  interval_cases (a % 4) <;> norm_num at * <;> omega

private theorem even_of_three_squares (a b c : ℕ)
    (h : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have ha := square_mod_four a
  have hb := square_mod_four b
  have hc := square_mod_four c
  have hm : (a ^ 2 % 4 + b ^ 2 % 4 + c ^ 2 % 4) % 4 = 0 := by simpa [Nat.add_mod] using h
  have ea : a ^ 2 % 4 = 0 := by omega
  have eb : b ^ 2 % 4 = 0 := by omega
  have ec : c ^ 2 % 4 = 0 := by omega
  have even_sq (x : ℕ) (hx : x ^ 2 % 4 = 0) : 2 ∣ x := by
    have hm2 : x ^ 2 % 2 = 0 := by omega
    have : x % 2 = 0 := by
      have ht := Nat.mod_lt x (by decide : 0 < 2)
      have hs : x ^ 2 % 2 = (x % 2) ^ 2 % 2 := by simp [Nat.pow_mod]
      interval_cases (x % 2) <;> norm_num at * <;> omega
    exact Nat.dvd_of_mod_eq_zero this
  exact ⟨even_sq a ea, even_sq b eb, even_sq c ec⟩

private theorem threeSquares_four (n : ℕ) : IsSumOfThreeSquares (4*n) ↔ IsSumOfThreeSquares n := by
  constructor
  · rintro ⟨a,b,c,h⟩
    have hv : (a^2+b^2+c^2) % 4 = 0 := by rw [← h]; omega
    obtain ⟨⟨a, rfl⟩,⟨b, rfl⟩,⟨c, rfl⟩⟩ := even_of_three_squares a b c hv
    refine ⟨a,b,c, ?_⟩
    nlinarith
  · rintro ⟨a,b,c,h⟩
    refine ⟨2*a,2*b,2*c, ?_⟩
    nlinarith

private theorem distinct_four (n : ℕ) : IsSumOfThreeDistinctNonzeroSquares (4*n) ↔ IsSumOfThreeDistinctNonzeroSquares n := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    have hv : (a^2+b^2+c^2) % 4 = 0 := by rw [← h]; omega
    obtain ⟨⟨a, rfl⟩,⟨b, rfl⟩,⟨c, rfl⟩⟩ := even_of_three_squares a b c hv
    refine ⟨a,b,c, by omega, by omega, by omega, ?_⟩
    nlinarith
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    refine ⟨2*a,2*b,2*c, by omega, by omega, by omega, ?_⟩
    nlinarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
private theorem finite_nonrepresentation :
    ∀ a b c : Fin 27, 0 < a.val → a.val < b.val → b.val < c.val →
      a.val ^ 2 + b.val ^ 2 + c.val ^ 2 ∉ exceptions := by
  decide +kernel

private theorem listed_core {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares s ∧ ¬ IsSumOfThreeDistinctNonzeroSquares s := by
  have hbound : s ≤ 697 := by
    have h : ∀ s ∈ exceptions, s ≤ 697 := by
      intro s hs
      fin_cases hs <;> decide
    exact h s hs
  constructor
  · fin_cases hs
    all_goals first
    | exact ⟨0, 0, 1, by decide⟩
    | exact ⟨0, 1, 1, by decide⟩
    | exact ⟨1, 1, 1, by decide⟩
    | exact ⟨0, 1, 2, by decide⟩
    | exact ⟨1, 1, 2, by decide⟩
    | exact ⟨0, 0, 3, by decide⟩
    | exact ⟨0, 1, 3, by decide⟩
    | exact ⟨1, 1, 3, by decide⟩
    | exact ⟨0, 2, 3, by decide⟩
    | exact ⟨0, 1, 4, by decide⟩
    | exact ⟨0, 3, 3, by decide⟩
    | exact ⟨1, 3, 3, by decide⟩
    | exact ⟨2, 3, 3, by decide⟩
    | exact ⟨0, 0, 5, by decide⟩
    | exact ⟨1, 1, 5, by decide⟩
    | exact ⟨1, 4, 4, by decide⟩
    | exact ⟨0, 3, 5, by decide⟩
    | exact ⟨0, 1, 6, by decide⟩
    | exact ⟨3, 3, 5, by decide⟩
    | exact ⟨1, 1, 7, by decide⟩
    | exact ⟨2, 2, 7, by decide⟩
    | exact ⟨0, 3, 7, by decide⟩
    | exact ⟨3, 3, 7, by decide⟩
    | exact ⟨0, 3, 8, by decide⟩
    | exact ⟨0, 1, 9, by decide⟩
    | exact ⟨0, 2, 9, by decide⟩
    | exact ⟨0, 4, 9, by decide⟩
    | exact ⟨1, 7, 7, by decide⟩
    | exact ⟨1, 1, 10, by decide⟩
    | exact ⟨1, 1, 11, by decide⟩
    | exact ⟨0, 3, 11, by decide⟩
    | exact ⟨1, 9, 9, by decide⟩
    | exact ⟨2, 2, 13, by decide⟩
    | exact ⟨3, 3, 13, by decide⟩
    | exact ⟨0, 7, 12, by decide⟩
    | exact ⟨5, 11, 11, by decide⟩
    | exact ⟨1, 1, 25, by decide⟩
    | exact ⟨0, 11, 24, by decide⟩
  · rintro ⟨a, b, c, ha, hab, hbc, he⟩
    have hc : c < 27 := by
      by_contra! h
      have hh : 27 ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left h 2
      omega
    exact finite_nonrepresentation ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hc⟩
      ha hab hbc (he ▸ hs)

private theorem listed_scale (i : ℕ) {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares (4 ^ i * s) ∧
      ¬ IsSumOfThreeDistinctNonzeroSquares (4 ^ i * s) := by
  induction i with
  | zero => simpa using listed_core hs
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact ⟨(threeSquares_four _).mpr ih.1, mt (distinct_four _).mp ih.2⟩
end Proof
end OMA.R_oeis_a004432_R2
end
-- STEP oeis-a004432.R2.H1
example : OMA.R_oeis_a004432_R2.H1 := by
  unfold OMA.R_oeis_a004432_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004432.R2.H1
-- STEP oeis-a004432.R2.H2
example : OMA.R_oeis_a004432_R2.H2 := by
  unfold OMA.R_oeis_a004432_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004432.R2.H2
-- STEP oeis-a004432.R2.H3
example : OMA.R_oeis_a004432_R2.H3 := by
  unfold OMA.R_oeis_a004432_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004432.R2.H3
-- STEP oeis-a004432.R2.H4
example : OMA.R_oeis_a004432_R2.H4 := by
  unfold OMA.R_oeis_a004432_R2.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a004432.R2.H4
-- END oeis-a004432.R2

-- ANC S oeis-a005432
section

/-!
# A005432: number of subgroups of `S_n` (Pyber's lower bound)

Source: https://oeis.org/A005432
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Pyber shows `c^{n²(1+o(1))} ≤ a(n) ≤ d^{n²(1+o(1))}` with `c = 2^{1/16}`, `d = 24^{1/6}`, and
conjectures that the lower bound is accurate, where `a(n)` is the number of subgroups of the
symmetric group `S_n`.

Conventions:
* "The lower bound is accurate": `a(n) = c^{n²(1+o(1))}`, i.e. `log a(n) / n² → log c = (log 2)/16`.
-/

namespace OMA.S_oeis_a005432

/-- The number of subgroups of `S_n`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (Subgroup (Equiv.Perm (Fin n)))

theorem main :
    Filter.Tendsto (fun n : ℕ => Real.log (a n) / (n : ℝ) ^ 2) Filter.atTop
      (nhds (Real.log 2 / 16)) := by
  sorry

end OMA.S_oeis_a005432


end

-- BEGIN oeis-a005432.R1
section

/-!
# Lower and upper bounds for A005432

The normalized logarithm converges when it eventually exceeds every strict lower
threshold and stays below every strict upper threshold.
-/

namespace OMA.R_oeis_a005432_R1

open Filter OMA.S_oeis_a005432

/-- Every threshold below the proposed limit is an eventual lower bound. -/
def H1 : Prop :=
  ∀ b : ℝ, b < Real.log 2 / 16 →
    ∀ᶠ n : ℕ in atTop, b < Real.log (a n) / (n : ℝ) ^ 2

/-- Every threshold above the proposed limit is an eventual upper bound. -/
def H2 : Prop :=
  ∀ b : ℝ, Real.log 2 / 16 < b →
    ∀ᶠ n : ℕ in atTop, Real.log (a n) / (n : ℝ) ^ 2 < b
end OMA.R_oeis_a005432_R1
end
-- STEP oeis-a005432.R1.H1
example : OMA.R_oeis_a005432_R1.H1 := by
  unfold OMA.R_oeis_a005432_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a005432.R1.H1
-- END oeis-a005432.R1

-- ANC S oeis-a005479
section

/-!
# A005479: Prime Lucas numbers (cf. A000032)

Source: https://oeis.org/A005479
Credit: @niclorusso

Conjectures (in the comments of A005479): 7, 47 and 2207 are the only a(n) mod 10 = 7. They are
also the only a(n) values where the Lucas index is not a prime.

Conventions:
* Lucas numbers (A000032): L(0) = 2, L(1) = 1, L(k+2) = L(k+1) + L(k). The terms of A005479 are the
  prime values of L.
* The Lucas index of a term p is the k with L(k) = p (it is unique for p > 1). The indices of the
  prime Lucas numbers are A001606: 0, 2, 4, 5, 7, 8, 11, 13, 16, 17, ...
* The second conjecture is read for indices k >= 1: the term 2 = L(0) has index 0, which is not a
  prime either, and the comment plainly does not mean it (it names only 7, 47 and 2207, with indices
  4, 8 and 16).
* Both conjectures are stated, as set equalities, joined by `∧`.
-/

namespace OMA.S_oeis_a005479

/-- The Lucas numbers: `L 0 = 2`, `L 1 = 1`, `L (k + 2) = L (k + 1) + L k`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | k + 2 => lucas (k + 1) + lucas k

/-- The two conjectures on A005479: the prime Lucas numbers congruent to 7 mod 10 are exactly 7, 47
and 2207, and these are also exactly the prime Lucas numbers `L k` with `k >= 1` not prime. -/
theorem main :
    {p : ℕ | (∃ k : ℕ, lucas k = p) ∧ p.Prime ∧ p % 10 = 7} = {7, 47, 2207} ∧
      {p : ℕ | ∃ k : ℕ, 1 ≤ k ∧ ¬ k.Prime ∧ lucas k = p ∧ p.Prime} = {7, 47, 2207} := by
  sorry

end OMA.S_oeis_a005479


end

-- BEGIN oeis-a005479.R1
section

-- Reduction oeis-a005479.R1 of A005479: Prime Lucas numbers (cf. A000032).
-- Credit: @sobrien032
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
OEIS A005479 records two conjectures: the prime Lucas numbers congruent to 7 modulo 10 are
exactly 7, 47 and 2207, and these are also exactly the prime Lucas numbers `L k` whose index
`k ≥ 1` is not prime. Both are equalities of sets, so each splits into its two inclusions.

`H1` is the finite check that 7 = L 4, 47 = L 8 and 2207 = L 16 lie in both sets: they are
prime, they end in the digit 7, and the indices 4, 8 and 16 are not prime.

`H2` is the open part: no other prime Lucas number ends in 7, and no other prime Lucas number
has an index `k ≥ 1` that is not prime. A prime `L k` with `k ≥ 1` not prime has `k` a power of
2. Modulo 10 the Lucas numbers repeat with period 12, ending in 7 exactly at the indices 4 and 8
modulo 12, which are not prime, and every `2 ^ m` with `m ≥ 2` lies in one of these classes. So
both parts of `H2` say that `L (2 ^ m)` is composite for every `m ≥ 5`.
-/

namespace OMA.R_oeis_a005479_R1

open OMA.S_oeis_a005479

/-- 7, 47 and 2207 are prime Lucas numbers congruent to 7 modulo 10, and each is `L k` for some
`k ≥ 1` that is not prime. -/
def H1 : Prop :=
  ({7, 47, 2207} : Set ℕ) ⊆ {p : ℕ | (∃ k : ℕ, lucas k = p) ∧ p.Prime ∧ p % 10 = 7} ∧
    ({7, 47, 2207} : Set ℕ) ⊆ {p : ℕ | ∃ k : ℕ, 1 ≤ k ∧ ¬ k.Prime ∧ lucas k = p ∧ p.Prime}

/-- The open part: every prime Lucas number congruent to 7 modulo 10, and every prime Lucas number
`L k` with `k ≥ 1` not prime, is 7, 47 or 2207. -/
def H2 : Prop :=
  {p : ℕ | (∃ k : ℕ, lucas k = p) ∧ p.Prime ∧ p % 10 = 7} ⊆ ({7, 47, 2207} : Set ℕ) ∧
    {p : ℕ | ∃ k : ℕ, 1 ≤ k ∧ ¬ k.Prime ∧ lucas k = p ∧ p.Prime} ⊆ ({7, 47, 2207} : Set ℕ)
end OMA.R_oeis_a005479_R1
end
-- STEP oeis-a005479.R1.H1
example : OMA.R_oeis_a005479_R1.H1 := by
  unfold OMA.R_oeis_a005479_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a005479.R1.H1
-- END oeis-a005479.R1

-- ANC S oeis-a005843
section

/-!
# A005843: The nonnegative even numbers: a(n) = 2n.

Source: https://oeis.org/A005843
Credit: @diegopluna

The entry's comments record two groups of conjectures. `main` states both, as a conjunction, in
the order the source gives them.

Conjectures 1 and 2 (Eric Desbiaux, Oct 28 2008), as corrected and proved by Sela Fried
(Dec 03 2025, "Proof of two conjectures stated in A005843", linked from the entry). Let
S(n) = sum_{k=1..n} (-1)^(k-1) * 2k be the n-th alternating partial sum of the sequence, let
P(n) = A002378(n) = n(n+1) and B(n) = 2 * A008794(n+1) = 2 * floor((n+1)/2)^2. Fried's
Theorem 1: for n in N,
  1. S(n) = (-1)^(n+1) * A052928(n+1);
  2. P(n) - 2 B(n) = -S(n).
Desbiaux's original comment wrote the second identity with A116471 = 2 * A008794, which is not
correct as stated (A116471 = 0, 2, 8, 8, 18, ... while 2 * A008794 = 0, 0, 2, 2, 8, ...); the
source says the corrected conjectures are true and points to Fried's note for the correction,
so the corrected form is stated here.

Conjecture 3 (Bob Selcoe, Mar 08 2015). For n > 2, a(n) = A020482(n) + A002373(n), "where all
sequences are infinite". A020482(n) is the greatest p with p, q both prime and p + q = 2n;
A002373(n) is the smallest prime in a decomposition of 2n into a sum of two odd primes.

Reading of the source:
* `a n = 2 * n` with the entry's offset 0.
* The alternating sums and identities 1 and 2 are taken over the integers. Fried's n ranges over
  N with S(2n-1) used for n in N, so the identities are stated for n >= 1.
* A052928(m) = 2 * floor(m/2) (the even numbers repeated, offset 0), A002378(n) = n(n+1)
  (offset 0), A008794(m) = floor(m/2)^2 (offset 0).
* Conjecture 3: "all sequences are infinite" is read as A020482(n) and A002373(n) being defined
  for every n > 2, that is, the sets they are the greatest/least element of are nonempty and
  have such an element. `IsGreatest`/`IsLeast` assert exactly that, together with the value.
  As the source remarks, this contains Goldbach's conjecture for every even number 2n >= 6.
-/

namespace OMA.S_oeis_a005843

/-- A005843(n): the nonnegative even numbers, a(n) = 2n. -/
def a (n : ℕ) : ℕ := 2 * n

/-- S(n): the n-th alternating partial sum of A005843, sum_{k=1..n} (-1)^(k-1) * 2k. -/
def altSum (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (a k : ℤ)

/-- A052928(m): the even numbers repeated, 2 * floor(m/2). -/
def A052928 (m : ℕ) : ℕ := 2 * (m / 2)

/-- A002378(n): the oblong numbers, n(n+1). -/
def A002378 (n : ℕ) : ℕ := n * (n + 1)

/-- A008794(m): the squares repeated, floor(m/2)^2. -/
def A008794 (m : ℕ) : ℕ := (m / 2) ^ 2

/-- The primes `p` for which `2n = p + q` with `q` prime: A020482(n) is the greatest of them. -/
def goldbachPrimes (n : ℕ) : Set ℕ := {p | p.Prime ∧ ∃ q, q.Prime ∧ p + q = 2 * n}

/-- The primes `p` in a decomposition `2n = p + q` into two odd primes: A002373(n) is the
least of them. -/
def oddGoldbachPrimes (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ Odd p ∧ ∃ q, q.Prime ∧ Odd q ∧ p + q = 2 * n}

theorem main :
    -- Conjecture 1 (Desbiaux, corrected by Fried): S(n) = (-1)^(n+1) * A052928(n+1).
    (∀ n : ℕ, 1 ≤ n → altSum n = (-1 : ℤ) ^ (n + 1) * (A052928 (n + 1) : ℤ)) ∧
    -- Conjecture 2 (Desbiaux, corrected by Fried): A002378(n) - 2 * (2 * A008794(n+1)) = -S(n).
    (∀ n : ℕ, 1 ≤ n →
      (A002378 n : ℤ) - 2 * (2 * (A008794 (n + 1) : ℤ)) = -altSum n) ∧
    -- Conjecture 3 (Selcoe): for n > 2, A020482(n) and A002373(n) exist and
    -- a(n) = A020482(n) + A002373(n).
    (∀ n : ℕ, 2 < n →
      ∃ g s : ℕ, IsGreatest (goldbachPrimes n) g ∧ IsLeast (oddGoldbachPrimes n) s ∧
        a n = g + s) := by
  sorry

end OMA.S_oeis_a005843


end

-- BEGIN oeis-a005843.R1
section

-- Reduction oeis-a005843.R1 of A005843: The nonnegative even numbers: a(n) = 2n.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a005843: the two alternating-sum identities, and the Goldbach part

`main` is a conjunction of three conjectures from the entry. They are independent, so each part
is its own step.

* `H1`: Conjectures 1 and 2 (Desbiaux, as corrected by Fried): the closed form of the alternating
  partial sums S(n) and the identity A002378(n) - 2 * (2 * A008794(n+1)) = -S(n). Fried proves
  both in the note linked from the entry.
* `H2`: Conjecture 3 (Selcoe): for n > 2, A020482(n) and A002373(n) exist and
  a(n) = A020482(n) + A002373(n). This contains Goldbach's conjecture for every 2n >= 6.
-/

namespace OMA.R_oeis_a005843_R1

/-- Conjectures 1 and 2: the alternating-sum identities. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    OMA.S_oeis_a005843.altSum n =
      (-1 : ℤ) ^ (n + 1) * (OMA.S_oeis_a005843.A052928 (n + 1) : ℤ)) ∧
  (∀ n : ℕ, 1 ≤ n →
    (OMA.S_oeis_a005843.A002378 n : ℤ) - 2 * (2 * (OMA.S_oeis_a005843.A008794 (n + 1) : ℤ)) =
      -OMA.S_oeis_a005843.altSum n)

/-- Conjecture 3: the Goldbach part. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ g s : ℕ, IsGreatest (OMA.S_oeis_a005843.goldbachPrimes n) g ∧
      IsLeast (OMA.S_oeis_a005843.oddGoldbachPrimes n) s ∧
      OMA.S_oeis_a005843.a n = g + s
end OMA.R_oeis_a005843_R1
end
-- STEP oeis-a005843.R1.H1
example : OMA.R_oeis_a005843_R1.H1 := by
  unfold OMA.R_oeis_a005843_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a005843.R1.H1
-- END oeis-a005843.R1

-- ANC S oeis-a006702
section

/-!
# OEIS A006702: the least Pell solution is half the recurrence constant of the convergents of √n

Source: https://oeis.org/A006702
`a(n)` is the least `x` such that `x^2 - n*y^2 = +-1`; when `n` is a square the trivial solution
`x = 1, y = 0` is taken, otherwise the least `x` satisfying either equation (T. D. Noe), offset 1,
terms 1, 1, 2, 1, 2, 5, 8, 3, 1, 3, 10, 7, 18, 15, 4, ...
Conjecture (Ralf Stephan, Dec 12 2013): apparently the generating function of the sequence of the
denominators of continued fraction convergents to `sqrt(n)` is always rational and of form
`p(x)/[1 - C*x^m + (-1)^m * x^(2m)]`, or equivalently the denominators satisfy the linear
recurrence `b(k+2m) = C*b(k+m) - (-1)^m * b(k)`. If so, then it seems that `a(n)` is half the
value of `C` for each nonsquare `n`, or 1. See A003285 for the conjecture regarding `m`. The same
conjectures apply to the sequences of the numerators of continued fraction convergents to
`sqrt(n)`. (The entry adds: "The conjecture is true, cf. link", Jan Ritsema van Eck, Mar 08 2021.)

Conventions. For nonsquare inputs, the continued fraction, period and convergents are defined as in
`statements/oeis-a003285.lean` (the companion conjecture about `m`). For nonsquare `n`, `m` is the
least positive period of the partial quotients starting at index 1. The convergents are indexed
from 0. Their numerators and denominators both satisfy the recurrence for every `k ≥ 0` with
`C = 2 * a n`; this states the recurrence and the value of `C` together. For square `n`, A003285
assigns period 0 and A006702 assigns `a n = 1`; no recurrence is asserted there. For nonsquare `n`
the equation needs `y > 0` (otherwise `x = 1, y = 0` would always be least).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a006702

/-- One step of the simple continued fraction remainder map on `ℝ`. -/
noncomputable def cfStep (x : ℝ) : ℝ :=
  if x = ⌊x⌋ then 0 else 1 / (x - ⌊x⌋)

/-- The `k`-th partial quotient of the simple continued fraction of `x`. -/
noncomputable def cfCoeff (x : ℝ) (k : ℕ) : ℤ :=
  ⌊Nat.iterate cfStep k x⌋

/-- The minimal period `A003285(d)` of the simple continued fraction of `sqrt(d)`. -/
noncomputable def cfPeriod (d : ℕ) : ℕ :=
  if IsSquare d then 0 else
    sInf {m : ℕ | 0 < m ∧ ∀ k : ℕ, 1 ≤ k →
      cfCoeff (Real.sqrt d) (k + m) = cfCoeff (Real.sqrt d) k}

/-- Numerator of the `k`-th convergent of the simple continued fraction of `x`. -/
noncomputable def convNum (x : ℝ) : ℕ → ℤ
  | 0 => cfCoeff x 0
  | 1 => cfCoeff x 1 * cfCoeff x 0 + 1
  | k + 2 => cfCoeff x (k + 2) * convNum x (k + 1) + convNum x k

/-- Denominator of the `k`-th convergent of the simple continued fraction of `x`. -/
noncomputable def convDen (x : ℝ) : ℕ → ℤ
  | 0 => 1
  | 1 => cfCoeff x 1
  | k + 2 => cfCoeff x (k + 2) * convDen x (k + 1) + convDen x k

/-- A006702: the least `x` with `x^2 - n*y^2 = ±1`, with `y > 0` unless `n` is a square. -/
noncomputable def a (n : ℕ) : ℕ :=
  if IsSquare n then 1 else
    sInf {x : ℕ | ∃ y : ℕ, 0 < y ∧
      ((x : ℤ) ^ 2 - n * (y : ℤ) ^ 2 = 1 ∨ (x : ℤ) ^ 2 - n * (y : ℤ) ^ 2 = -1)}

theorem main :
    ∀ n : ℕ, ¬ IsSquare n →
      let m := cfPeriod n
      (∀ k : ℕ, (convDen (Real.sqrt n) (k + 2 * m) : ℚ) =
          2 * (a n : ℚ) * convDen (Real.sqrt n) (k + m) - (-1) ^ m * convDen (Real.sqrt n) k) ∧
      (∀ k : ℕ, (convNum (Real.sqrt n) (k + 2 * m) : ℚ) =
          2 * (a n : ℚ) * convNum (Real.sqrt n) (k + m) - (-1) ^ m * convNum (Real.sqrt n) k) := by
  sorry

end OMA.S_oeis_a006702


end

-- BEGIN oeis-a006702.R1
section

/-! Reduction oeis-a006702.R1 of A006702 (convergents of sqrt n satisfy
b(k+2m) = 2 a(n) b(k+m) - (-1)^m b(k)).

Proved here: the whole linear-recurrence part. From periodicity of the partial quotients
(from index 1, period m) the transfer matrices over one period are all conjugate, so they share
trace T and determinant (-1)^m, and Cayley-Hamilton gives
b(k+2m) = T b(k+m) - (-1)^m b(k) for numerators and denominators and every k, with
T = q_m + p_(m-1) - a_0 q_(m-1).

Left over: H1, Lagrange's theorem (the partial quotients of sqrt n are periodic from index 1),
and H2, the Pell identification: that trace equals twice the least x with x^2 - n y^2 = +-1. -/

namespace OMA.R_oeis_a006702_R1

open OMA.S_oeis_a006702

/-- Lagrange: the partial quotients of `sqrt n` are periodic from index 1. -/
def H1 : Prop := ∀ n : ℕ, ¬ IsSquare n → ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, 1 ≤ k →
  cfCoeff (Real.sqrt n) (k + m) = cfCoeff (Real.sqrt n) k

/-- Pell: the trace of the period matrix is twice the least solution `x`. -/
def H2 : Prop := ∀ n : ℕ, ¬ IsSquare n →
  convDen (Real.sqrt n) (cfPeriod n) + convNum (Real.sqrt n) (cfPeriod n - 1)
    - cfCoeff (Real.sqrt n) 0 * convDen (Real.sqrt n) (cfPeriod n - 1) = 2 * (a n : ℤ)

lemma ch (X : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    (X * X) i j = X.trace * X i j - X.det * (if i = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

lemma tr_conj (c : ℤ) (X Y : Matrix (Fin 2) (Fin 2) ℤ)
    (h : !![c, 1; 1, 0] * X = Y * !![c, 1; 1, 0]) : X.trace = Y.trace := by
  have e10 := congrFun (congrFun h 1) 0
  have e01 := congrFun (congrFun h 0) 1
  have e11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e10 e01 e11
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  linear_combination e10 + e01 - c * e11

lemma per (A : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (m : ℕ) (hA : ∀ k, A (k + m) = A k)
    (cA : ℕ → ℤ) (hAc : ∀ k, A k = !![cA k, 1; 1, 0])
    (R : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℤ) (hR0 : ∀ k, R k 0 = 1)
    (hRs : ∀ k j, R k (j + 1) = R k j * A (k + j))
    (V : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (hV : ∀ k, V (k + 1) = V k * A k) :
    (∀ k j, V (k + j) = V k * R k j) ∧
    ∀ k i j, V (k + 2 * m) i j = (R 0 m).trace * V (k + m) i j - (-1 : ℤ) ^ m * V k i j := by
  have L1 : ∀ k j, V (k + j) = V k * R k j := by
    intro k j
    induction j with
    | zero => simp [hR0]
    | succ j ih =>
      show V (k + j + 1) = _
      rw [hV, ih, hRs, mul_assoc]
  have L2 : ∀ j k, R (k + m) j = R k j := by
    intro j
    induction j with
    | zero => intro k; rw [hR0, hR0]
    | succ j ih =>
      intro k
      rw [hRs, hRs, ih, show k + m + j = k + j + m by omega, hA]
  have L3 : ∀ j k, A k * R (k + 1) j = R k (j + 1) := by
    intro j
    induction j with
    | zero => intro k; rw [hR0, hRs, hR0]; simp
    | succ j ih =>
      intro k
      rw [hRs (k + 1) j, ← mul_assoc, ih k, hRs k (j + 1), show k + 1 + j = k + (j + 1) by omega]
  have L4 : ∀ k, (R (k + 1) m).trace = (R k m).trace := by
    intro k
    apply tr_conj (cA k)
    rw [← hAc, L3, hRs, hA]
  have L5 : ∀ k, (R k m).trace = (R 0 m).trace := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [L4, ih]
  have L6 : ∀ k j, (R k j).det = (-1 : ℤ) ^ j := by
    intro k j
    induction j with
    | zero => simp [hR0]
    | succ j ih =>
      rw [hRs, Matrix.det_mul, ih, hAc]
      simp [Matrix.det_fin_two, pow_succ]
  refine ⟨L1, fun k i j => ?_⟩
  have h1 := L1 k m
  have h2 := L1 (k + m) m
  rw [L2] at h2
  have e : V (k + 2 * m) = V k * (R k m * R k m) := by
    rw [show k + 2 * m = k + m + m by ring, h2, h1, mul_assoc]
  have c0 := ch (R k m) 0 j
  have c1 := ch (R k m) 1 j
  rw [L5, L6] at c0 c1
  rw [e, h1]
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two] at c0 c1 ⊢
    linear_combination (V k i 0) * c0 + (V k i 1) * c1
  · simp [Matrix.mul_apply, Fin.sum_univ_two] at c0 c1 ⊢
    linear_combination (V k i 0) * c0 + (V k i 1) * c1

lemma key (c p q : ℕ → ℤ) (m : ℕ) (hm : 0 < m) (T : ℤ)
    (hc : ∀ k, 1 ≤ k → c (k + m) = c k)
    (hp0 : p 0 = c 0) (hp1 : p 1 = c 1 * c 0 + 1)
    (hp : ∀ k, p (k + 2) = c (k + 2) * p (k + 1) + p k)
    (hq0 : q 0 = 1) (hq1 : q 1 = c 1)
    (hq : ∀ k, q (k + 2) = c (k + 2) * q (k + 1) + q k)
    (hT : q m + p (m - 1) - c 0 * q (m - 1) = T) (k : ℕ) :
    p (k + 2 * m) = T * p (k + m) - (-1) ^ m * p k ∧
    q (k + 2 * m) = T * q (k + m) - (-1) ^ m * q k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hT
  obtain ⟨V, hV0, hVs⟩ : ∃ V : ℕ → Matrix (Fin 2) (Fin 2) ℤ, V 0 = !![c 0, 1; 1, 0] ∧
      ∀ j, V (j + 1) = !![p (j + 1), p j; q (j + 1), q j] :=
    ⟨fun j => match j with
      | 0 => !![c 0, 1; 1, 0]
      | j + 1 => !![p (j + 1), p j; q (j + 1), q j], rfl, fun _ => rfl⟩
  obtain ⟨R, hR0, hRs⟩ : ∃ R : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℤ, (∀ k, R k 0 = 1) ∧
      ∀ k j, R k (j + 1) = R k j * !![c (k + j + 1), 1; 1, 0] :=
    ⟨fun k j => Nat.rec 1 (fun i X => X * !![c (k + i + 1), 1; 1, 0]) j,
      fun _ => rfl, fun _ _ => rfl⟩
  have hV : ∀ j, V (j + 1) = V j * !![c (j + 1), 1; 1, 0] := by
    intro j
    cases j with
    | zero =>
      rw [hVs, hV0]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hp0, hp1, hq0, hq1] <;> ring
    | succ j =>
      rw [hVs, hVs]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hq] <;> ring
  have hA : ∀ j, (!![c (j + (m' + 1) + 1), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)
      = !![c (j + 1), 1; 1, 0] := by
    intro j
    rw [show j + (m' + 1) + 1 = j + 1 + (m' + 1) by omega, hc (j + 1) (by omega)]
  obtain ⟨L1, hmain⟩ := per (fun j => !![c (j + 1), 1; 1, 0]) (m' + 1) hA (fun j => c (j + 1))
    (fun _ => rfl) R hR0 hRs V hV
  have htr : (R 0 (m' + 1)).trace = T := by
    have h := L1 0 (m' + 1)
    rw [zero_add, hVs, hV0] at h
    have e10 := congrFun (congrFun h 1) 0
    have e01 := congrFun (congrFun h 0) 1
    have e11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e10 e01 e11
    rw [Matrix.trace_fin_two]
    linear_combination hT - e10 - e01 + c 0 * e11
  have e01 := hmain (k + 1) 0 1
  have e11 := hmain (k + 1) 1 1
  rw [htr, show k + 1 + 2 * (m' + 1) = k + 2 * (m' + 1) + 1 by ring,
    show k + 1 + (m' + 1) = k + (m' + 1) + 1 by ring, hVs, hVs, hVs] at e01 e11
  simp at e01 e11
  exact ⟨by linear_combination e01, by linear_combination e11⟩
end OMA.R_oeis_a006702_R1
end
-- STEP oeis-a006702.R1.H1
example : OMA.R_oeis_a006702_R1.H1 := by
  unfold OMA.R_oeis_a006702_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a006702.R1.H1
-- STEP oeis-a006702.R1.H2
example : OMA.R_oeis_a006702_R1.H2 := by
  unfold OMA.R_oeis_a006702_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a006702.R1.H2
-- END oeis-a006702.R1

-- ANC S oeis-a008848
section

/-!
# A008848: Squares whose sum of divisors is a square

Source: https://oeis.org/A008848
Credit: @niclorusso

Conjectures (Antti Karttunen, Jul 03 2023, (2) corrected in May 11 2024, in the comments of
A008848): (1) a(2) = 81 is the only prime power (A246655) in this sequence. (2) 81 and 400 are only
terms x for which sigma(x) is in A246655. (3) x = 1 is the only such term that sigma(x) is also a
term.

Conventions:
* The terms are the positive squares x such that sigma(x) is a square, where sigma(x) is the sum of
  the divisors of x (`ArithmeticFunction.sigma 1 x`). The first terms are 1, 81, 400, 32400.
* A246655 is the prime powers p^k with p prime and k >= 1 (so 1 is excluded): Mathlib's
  `IsPrimePow`.
* All three conjectures are stated, as set equalities, joined by `∧`.
-/

namespace OMA.S_oeis_a008848

open ArithmeticFunction

/-- `x` is a term of A008848: a positive square whose sum of divisors is a square. -/
def IsTerm (x : ℕ) : Prop :=
  0 < x ∧ IsSquare x ∧ IsSquare (sigma 1 x)

/-- Karttunen's three conjectures on A008848. -/
theorem main :
    {x : ℕ | IsTerm x ∧ IsPrimePow x} = {81} ∧
      {x : ℕ | IsTerm x ∧ IsPrimePow (sigma 1 x)} = {81, 400} ∧
        {x : ℕ | IsTerm x ∧ IsTerm (sigma 1 x)} = {1} := by
  sorry

end OMA.S_oeis_a008848


end

-- BEGIN oeis-a008848.R1
section

-- Reduction oeis-a008848.R1 of OEIS A008848 (squares whose sum of divisors is a square)
-- Credit: @Ciphore
-- Karttunen's three conjectures are independent set equalities with genuinely distinct
-- mathematical content. The positive instances are verified below by direct computation
-- (`σ(81) = 121 = 11^2`, `σ(400) = 961 = 31^2`, `σ(1) = 1`), so each hypothesis is the
-- pure EXCLUSION core of one conjecture. Each H becomes its own step once this file is
-- accepted; proving all three closes the problem.
--
-- H1 (prime-power exclusion): a prime power `x = p^k` that is a square must have `k = 2j`
--    even, and then `σ(x) = 1 + p + … + p^(2j)` is a geometric sum with an odd number of
--    terms. Requiring this sum to be a perfect square is an exponential Diophantine equation
--    of Lebesgue–Nagell type; `81 = 3^4` with `σ(81) = 121 = 11^2` is conjecturally the
--    only solution.
-- H2 (sigma prime-power exclusion): the inverse-image problem — `σ` is multiplicative, so
--    `σ(x)` being a single prime power forces severe constraints on the coprime factorization
--    of `x`; conjecturally only `81` and `400` qualify.
-- H3 (iteration exclusion): the dynamical core — `σ` mapping squares-with-square-σ back into
--    the sequence. Conjecturally only the trivial case `x = 1` survives iteration.

namespace OMA.R_oeis_a008848_R1

open ArithmeticFunction
open OMA.S_oeis_a008848

/-- The prime-power exclusion core: no prime-power term except `81`. -/
def H1 : Prop := {x : ℕ | IsTerm x ∧ IsPrimePow x} ⊆ {81}

/-- The sigma-prime-power exclusion core: no term with prime-power σ except `81` and `400`. -/
def H2 : Prop := {x : ℕ | IsTerm x ∧ IsPrimePow (sigma 1 x)} ⊆ {81, 400}

/-- The iteration exclusion core: no term whose σ is again a term, except `1`. -/
def H3 : Prop := {x : ℕ | IsTerm x ∧ IsTerm (sigma 1 x)} ⊆ {1}

theorem sigma_81 : sigma 1 81 = 121 := by decide
theorem sigma_400 : sigma 1 400 = 961 := by decide
theorem sigma_1 : sigma 1 1 = 1 := by decide
end OMA.R_oeis_a008848_R1
end
-- STEP oeis-a008848.R1.H1
example : OMA.R_oeis_a008848_R1.H1 := by
  unfold OMA.R_oeis_a008848_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a008848.R1.H1
-- END oeis-a008848.R1

-- ANC S oeis-a014201
section

/-!
# OEIS A014201: lattice points in `x² + xy + y² ≤ n`

Source: https://oeis.org/A014201
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of integer solutions of `x² + xy + y² ≤ n` other than `(0, 0)`. Conjecture
(Cloitre, 2012): `a(n) = 2 (π/√3) n + O(n^(1/4 + ε))` for every `ε > 0`.
-/

namespace OMA.S_oeis_a014201

open Asymptotics Filter

/-- Number of `(x, y) ≠ (0, 0)` with `x² + xy + y² ≤ n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {v : ℤ × ℤ | v ≠ (0, 0) ∧ v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2 ≤ n}.ncard

/-- `a(n) - (2π/√3) n = O(n^(1/4 + ε))` for every `ε > 0`. -/
theorem main : ∀ ε : ℝ, 0 < ε →
    (fun n : ℕ => (a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
  sorry

end OMA.S_oeis_a014201


end

-- BEGIN oeis-a014201.R1
section

namespace OMA.R_oeis_a014201_R1

open Asymptotics Filter OMA.S_oeis_a014201

def H1 : Prop :=
  (fun n : ℕ => (a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2)

def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
  (fun n : ℕ => (a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε)
end OMA.R_oeis_a014201_R1
end
-- STEP oeis-a014201.R1.H1
example : OMA.R_oeis_a014201_R1.H1 := by
  unfold OMA.R_oeis_a014201_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a014201.R1.H1
-- END oeis-a014201.R1

-- ANC S oeis-a016742
section

/-!
# OEIS A016742: regular Hadamard matrices exist exactly in even-square orders

Source: https://oeis.org/A016742
`A016742` lists the even squares `4m²`. Comment on the entry: it is conjectured that a regular
Hadamard matrix of order `n` exists iff `n` is an even square (cf. Seberry–Yamada,
Th. 10.11). A Hadamard matrix is regular if all its row and column sums are equal.

Conventions. A Hadamard matrix of order `n ≥ 1` is an `n × n` matrix with entries `±1` and
`H Hᵀ = n I`. The trivial order `1` (the matrix `(1)`, which is regular) is excluded, so `n ≥ 2`.

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a016742

open Matrix

/-- `H` is a regular Hadamard matrix. -/
def IsRegularHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
    ∃ s : ℤ, (∀ i, ∑ j, H i j = s) ∧ ∀ j, ∑ i, H i j = s

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ((∃ H : Matrix (Fin n) (Fin n) ℤ, IsRegularHadamard H) ↔ ∃ m : ℕ, n = (2 * m) ^ 2) := by
  sorry

end OMA.S_oeis_a016742


end

-- BEGIN oeis-a016742.R1
section

/-! The conjecture recorded at OEIS A016742 is an equivalence: for `n ≥ 2`, a regular Hadamard
matrix of order `n` exists if and only if `n` is an even square `(2m)^2`.

The forward direction is classical: if `H` is a regular Hadamard matrix with common row and
column sum `s`, summing all entries of `H Hᵀ = n I` gives `n s^2 = n^2`, so `n = s^2`; the
orthogonality of two distinct rows of `±1` entries makes `n` even, hence `s` even and
`n = (2m)^2`. It is `H1`.

The backward direction (a regular Hadamard matrix exists in every even-square order) is the
open part; it contains the Hadamard conjecture for these orders. It is `H2`. -/

namespace OMA.R_oeis_a016742_R1

/-- The classical direction: the order of a regular Hadamard matrix is an even square. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (∃ H : Matrix (Fin n) (Fin n) ℤ, OMA.S_oeis_a016742.IsRegularHadamard H) →
    ∃ m : ℕ, n = (2 * m) ^ 2

/-- The open direction: every even-square order carries a regular Hadamard matrix. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (∃ m : ℕ, n = (2 * m) ^ 2) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ, OMA.S_oeis_a016742.IsRegularHadamard H
end OMA.R_oeis_a016742_R1
end
-- STEP oeis-a016742.R1.H1
example : OMA.R_oeis_a016742_R1.H1 := by
  unfold OMA.R_oeis_a016742_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a016742.R1.H1
-- END oeis-a016742.R1

-- ANC S oeis-a022558
section

/-!
# A022558: The patterns 1342 and the pair 2143, 415263 have equal avoidance counts

Source: https://oeis.org/A022558 (conjecture by Alexander Burstein)
Credit: @Alienchisel

A pattern occurs when the values at a strictly increasing selection of positions
have the same relative order as the displayed pattern. The selection can skip positions.
-/

namespace OMA.S_oeis_a022558

/-- There is no increasing selection of positions whose values have the given relative order. -/
def AvoidsPattern {n k : ℕ} (perm : Equiv.Perm (Fin n)) (pattern : Fin k → ℕ) : Prop :=
  ¬ ∃ positions : Fin k ↪o Fin n, ∀ i j : Fin k,
    perm (positions i) < perm (positions j) ↔ pattern i < pattern j

theorem main : ∀ n : ℕ,
    Nat.card {perm : Equiv.Perm (Fin n) // AvoidsPattern perm ![1, 3, 4, 2]} =
      Nat.card {perm : Equiv.Perm (Fin n) //
        AvoidsPattern perm ![2, 1, 4, 3] ∧ AvoidsPattern perm ![4, 1, 5, 2, 6, 3]} := by
  sorry

end OMA.S_oeis_a022558


end

-- BEGIN oeis-a022558.R1
section

-- Credit: @qu1r0ra

/-!
Reduction of `OMA.S_oeis_a022558.main` (OEIS A022558: `Av(1342)` vs `Av(2143, 415263)`)
to two holonomic recurrence hypotheses.

* `H1`: the 1342-avoidance counts satisfy Bóna's second-order P-recursive recurrence
  `(k + 4) * a(k + 4) = (7k + 6) * a(k + 3) + (8k + 28) * a(k + 2)` for all `k : ℕ`.
* `H2`: the `(2143, 415263)`-avoidance counts satisfy the same recurrence for all `k : ℕ`.

The base cases `n ≤ 3` hold unconditionally because no strictly increasing map
`Fin 4 ↪o Fin n` or `Fin 6 ↪o Fin n` exists when `n ≤ 3`, so both avoidance sets coincide
with all of `Equiv.Perm (Fin n)`. Strong induction then yields equality for all `n : ℕ`.
-/

namespace OMA.R_oeis_a022558_R1

def H1 : Prop :=
  ∀ k : ℕ,
    (k + 4) * Nat.card {perm : Equiv.Perm (Fin (k + 4)) //
        OMA.S_oeis_a022558.AvoidsPattern perm ![1, 3, 4, 2]} =
      (7 * k + 6) * Nat.card {perm : Equiv.Perm (Fin (k + 3)) //
        OMA.S_oeis_a022558.AvoidsPattern perm ![1, 3, 4, 2]} +
      (8 * k + 28) * Nat.card {perm : Equiv.Perm (Fin (k + 2)) //
        OMA.S_oeis_a022558.AvoidsPattern perm ![1, 3, 4, 2]}

def H2 : Prop :=
  ∀ k : ℕ,
    (k + 4) * Nat.card {perm : Equiv.Perm (Fin (k + 4)) //
        OMA.S_oeis_a022558.AvoidsPattern perm ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern perm ![4, 1, 5, 2, 6, 3]} =
      (7 * k + 6) * Nat.card {perm : Equiv.Perm (Fin (k + 3)) //
        OMA.S_oeis_a022558.AvoidsPattern perm ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern perm ![4, 1, 5, 2, 6, 3]} +
      (8 * k + 28) * Nat.card {perm : Equiv.Perm (Fin (k + 2)) //
        OMA.S_oeis_a022558.AvoidsPattern perm ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern perm ![4, 1, 5, 2, 6, 3]}

section

lemma orderEmb_val_ge {k n : ℕ} (f : Fin k ↪o Fin n) :
    ∀ m : ℕ, (hm : m < k) → m ≤ (f ⟨m, hm⟩).val := by
  intro m
  induction m with
  | zero =>
    intro _
    exact Nat.zero_le _
  | succ m ih =>
    intro hm
    have hlt : f ⟨m, by omega⟩ < f ⟨m + 1, hm⟩ :=
      f.strictMono (by show m < m + 1; omega)
    have hle : m ≤ (f ⟨m, by omega⟩).val := ih (by omega)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hlt)

lemma avoidsPattern_of_lt {n k : ℕ} (h : n < k) (perm : Equiv.Perm (Fin n))
    (pattern : Fin k → ℕ) : OMA.S_oeis_a022558.AvoidsPattern perm pattern := by
  rintro ⟨f, _⟩
  have hle : n ≤ (f ⟨n, h⟩).val := orderEmb_val_ge f n h
  exact Nat.not_lt_of_ge hle (f ⟨n, h⟩).isLt

lemma base_eq (n : ℕ) (hn : n ≤ 3) :
    Nat.card {perm : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern perm ![1, 3, 4, 2]} =
      Nat.card {perm : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern perm ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern perm ![4, 1, 5, 2, 6, 3]} := by
  have h1 : ∀ perm : Equiv.Perm (Fin n),
      OMA.S_oeis_a022558.AvoidsPattern perm ![1, 3, 4, 2] :=
    fun perm => avoidsPattern_of_lt (by omega) perm ![1, 3, 4, 2]
  have h2 : ∀ perm : Equiv.Perm (Fin n),
      OMA.S_oeis_a022558.AvoidsPattern perm ![2, 1, 4, 3] ∧
        OMA.S_oeis_a022558.AvoidsPattern perm ![4, 1, 5, 2, 6, 3] :=
    fun perm =>
      ⟨avoidsPattern_of_lt (by omega) perm ![2, 1, 4, 3],
        avoidsPattern_of_lt (by omega) perm ![4, 1, 5, 2, 6, 3]⟩
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv h1)).trans
    (Nat.card_congr (Equiv.subtypeUnivEquiv h2)).symm

end
end OMA.R_oeis_a022558_R1
end
-- STEP oeis-a022558.R1.H1
example : OMA.R_oeis_a022558_R1.H1 := by
  unfold OMA.R_oeis_a022558_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a022558.R1.H1
-- END oeis-a022558.R1

-- ANC S oeis-a023192
section

/-!
# A023192: Infinitely-recurring prime patterns on 3 consecutive integers

Source: https://oeis.org/A023192
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture:
There are exactly five prime/composite patterns of length 3 that occur infinitely often on
three consecutive integers `(k, k + 1, k + 2)`, namely `ccc`, `ccp`, `cpc`, `pcc`, and `pcp`.

Conventions:
- `pattern3 k` is the triple `(Nat.Prime k, Nat.Prime (k + 1), Nat.Prime (k + 2))` of booleans
  (with `true` for prime `p` and `false` for nonprime `c`).
- For `k ≥ 4`, nonprime coincides with composite, which does not affect infinitude.
-/

namespace OMA.S_oeis_a023192

noncomputable def pattern3 (k : ℕ) : Bool × Bool × Bool :=
  (decide (Nat.Prime k), decide (Nat.Prime (k + 1)), decide (Nat.Prime (k + 2)))

theorem main :
    {pat : Bool × Bool × Bool | Set.Infinite {k : ℕ | pattern3 k = pat}} =
      {(false, false, false), (false, false, true), (false, true, false),
       (true, false, false), (true, false, true)} := by
  sorry

end OMA.S_oeis_a023192


end

-- BEGIN oeis-a023192.R1
section

-- Reduction oeis-a023192.R1 of A023192: the prime patterns of length 3 that occur infinitely often
-- are exactly ccc, ccp, cpc, pcc and pcp.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A023192 to twin primes
Credit: @loopstudioapp

Proved here: ppp, ppc and cpp occur only finitely often (two consecutive primes are 2 and 3),
ccc occurs for every k = 6j + 8, and cpc occurs at k = p - 1 for every prime p >= 5.
Left: pcp occurs infinitely often, the twin prime conjecture (H1), and pcc and ccp occur
infinitely often (H2), which is elementary: among p, p + 2, p + 4 one is divisible by 3.
-/

namespace OMA.R_oeis_a023192_R1

open OMA.S_oeis_a023192

def H1 : Prop := Set.Infinite {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}

def H2 : Prop :=
  Set.Infinite {p : ℕ | Nat.Prime p ∧ ¬ Nat.Prime (p + 1) ∧ ¬ Nat.Prime (p + 2)} ∧
    Set.Infinite {k : ℕ | ¬ Nat.Prime k ∧ ¬ Nat.Prime (k + 1) ∧ Nat.Prime (k + 2)}

lemma pat_iff (k : ℕ) (a b c : Bool) :
    pattern3 k = (a, b, c) ↔
      (decide (Nat.Prime k) = a ∧ decide (Nat.Prime (k + 1)) = b ∧
        decide (Nat.Prime (k + 2)) = c) := by
  simp [pattern3]

lemma np_of_dvd {n d : ℕ} (hd : d ∣ n) (h1 : 1 < d) (hlt : d < n) : ¬ Nat.Prime n := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

lemma consec {k : ℕ} (h1 : Nat.Prime k) (h2 : Nat.Prime (k + 1)) : k = 2 := by
  rcases h1.eq_two_or_odd' with h | h
  · exact h
  · exfalso
    have he : 2 ∣ k + 1 := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j + 1, by omega⟩
    rcases h2.eq_one_or_self_of_dvd 2 he with h' | h'
    · omega
    · have : k = 1 := by omega
      subst this
      exact Nat.not_prime_one h1

lemma fin_pp (c : Bool) : Set.Finite {k : ℕ | pattern3 k = (true, true, c)} := by
  apply (Set.finite_Iic 2).subset
  intro k hk
  simp only [Set.mem_setOf_eq, pat_iff, decide_eq_true_eq] at hk
  simp only [Set.mem_Iic]
  have := consec hk.1 hk.2.1
  omega

lemma fin_cpp : Set.Finite {k : ℕ | pattern3 k = (false, true, true)} := by
  apply (Set.finite_Iic 2).subset
  intro k hk
  simp only [Set.mem_setOf_eq, pat_iff, decide_eq_true_eq] at hk
  simp only [Set.mem_Iic]
  have := consec hk.2.1 hk.2.2
  omega

lemma inf_ccc : Set.Infinite {k : ℕ | pattern3 k = (false, false, false)} := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨6 * a + 8, ?_, by omega⟩
  simp only [Set.mem_setOf_eq, pat_iff, decide_eq_false_iff_not]
  refine ⟨np_of_dvd (d := 2) ⟨3 * a + 4, by ring⟩ (by norm_num) (by omega),
    np_of_dvd (d := 3) ⟨2 * a + 3, by ring⟩ (by norm_num) (by omega),
    np_of_dvd (d := 2) ⟨3 * a + 5, by ring⟩ (by norm_num) (by omega)⟩

lemma inf_cpc : Set.Infinite {k : ℕ | pattern3 k = (false, true, false)} := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp5, hp⟩ := Nat.exists_infinite_primes (a + 5)
  rcases hp.eq_two_or_odd' with h2 | ⟨j, hj⟩
  · omega
  refine ⟨p - 1, ?_, by omega⟩
  simp only [Set.mem_setOf_eq, pat_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨np_of_dvd (d := 2) ⟨j, by omega⟩ (by norm_num) (by omega), ?_,
    np_of_dvd (d := 2) ⟨j + 1, by omega⟩ (by norm_num) (by omega)⟩
  rwa [show p - 1 + 1 = p by omega]
end OMA.R_oeis_a023192_R1
end
-- STEP oeis-a023192.R1.H2
example : OMA.R_oeis_a023192_R1.H2 := by
  unfold OMA.R_oeis_a023192_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a023192.R1.H2
-- END oeis-a023192.R1
