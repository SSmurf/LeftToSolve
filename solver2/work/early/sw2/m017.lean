import Mathlib
set_option maxHeartbeats 40000

-- ANC S oeis-a338263
section

/-!
# OEIS A338263: 2w^2 + x^2 + y^2 + z^2 with w(3x+7y+10z) a square

Source: https://oeis.org/A338263
Credit: Sudharsan Rajendiran

A338263(n) counts the ways to write `8n+7` as `2w^2 + x^2 + y^2 + z^2` with `w, x, y, z` nonnegative
integers such that `w(3x+7y+10z)` is a square and also one of `w, x, y, z` is a square.
Zhi-Wei Sun's conjectures from the entry:

Conjecture 1: each nonnegative integer can be written as `2w^2 + x^2 + y^2 + z^2` with
`w, x, y, z` nonnegative integers such that `w(3x+7y+10z)` is a square and one of `w, x, y, z` is
also a square. (The entry notes this is equivalent to `a(n) > 0` for all `n`.)

Conjecture 2: if `(a, b)` is among the ordered pairs `(1,2), (1,3), (2,4), (2,5), (2,8), (2,24),
(6,8), (6,32), (9,12), (18,24)`, then each `n = 0, 1, ...` can be written as
`2w^2 + x^2 + y^2 + z^2` with `w, x, y, z` nonnegative integers such that `w(ax+by)` is a square.

Conventions: we state both conjectures in their explicit representation form (not via the
counting function, whose listed data appear to have been computed without the condition that one
of `w, x, y, z` is a square). Squares are `IsSquare` on `ℕ` (so `0` is a square). Both conjectures
were checked numerically for all integers below 1500.
-/

namespace OMA.S_oeis_a338263

/-- The pairs `(a, b)` of Conjecture 2. -/
def pairs : Finset (ℕ × ℕ) :=
  {(1, 2), (1, 3), (2, 4), (2, 5), (2, 8), (2, 24), (6, 8), (6, 32), (9, 12), (18, 24)}

theorem main :
    (∀ m : ℕ, ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)) ∧
    (∀ ab ∈ pairs, ∀ m : ℕ, ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (ab.1 * x + ab.2 * y))) := by
  sorry

end OMA.S_oeis_a338263


end

-- BEGIN oeis-a338263.R1
section

-- Reduction oeis-a338263.R1 of A338263: 2w^2 + x^2 + y^2 + z^2 with w(3x + 7y + 10z) a square, and the pair variants.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A338263 to `m` and `4 m` with `m ≡ 7 (mod 8)`
Credit: @loopstudioapp

Taking `w = 0` makes every product `0` and `w` a square, so every sum of three squares works,
in both parts. Multiplying all four variables by 4 multiplies each product by 16 and `w` by 16,
so a representation of `m` gives one of `16 m`. Writing `n = 16^a m` with `16 ∤ m`, the numbers
left are `m ≡ 7 (mod 8)` and `4 m` with `m ≡ 7 (mod 8)` (for `4 m` with `m % 8 ≠ 7`, double a
three-square representation).
H1 is the needed part of Legendre's three-square theorem (true, but not in Mathlib).
H2 and H3 are the open cores of the two parts.
-/

namespace OMA.R_oeis_a338263_R1

/-- Legendre's three-square theorem for `n` with `4 ∤ n` and `n % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- Part 1 for `m` and `4 m` with `m ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

/-- Part 2 for `m` and `4 m` with `m ≡ 7 (mod 8)`. -/
def H3 : Prop :=
  ∀ ab ∈ OMA.S_oeis_a338263.pairs, ∀ m : ℕ, m % 8 = 7 → ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (ab.1 * x + ab.2 * y))

theorem reduce16 (P : ℕ → Prop) (h1 : H1) (h0 : P 0) (hs : ∀ n, P n → P (16 * n))
    (h3 : ∀ a b c : ℕ, P (a ^ 2 + b ^ 2 + c ^ 2)) (h7 : ∀ m, m % 8 = 7 → P m ∧ P (4 * m)) :
    ∀ n, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h16 : 16 ∣ n
    · obtain ⟨k, rfl⟩ := h16
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simpa using h0
      · exact hs k (ih k (by omega))
    · by_cases h4 : 4 ∣ n
      · obtain ⟨k, rfl⟩ := h4
        have hk4 : ¬ 4 ∣ k := by omega
        by_cases h7k : k % 8 = 7
        · exact (h7 k h7k).2
        · obtain ⟨a, b, c, h⟩ := h1 k hk4 h7k
          have e : 4 * k = (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 := by rw [h]; ring
          rw [e]; exact h3 _ _ _
      · by_cases h7n : n % 8 = 7
        · exact (h7 n h7n).1
        · obtain ⟨a, b, c, h⟩ := h1 n h4 h7n
          rw [h]; exact h3 a b c

theorem sq4 {w : ℕ} (h : IsSquare w) : IsSquare (4 * w) := by
  obtain ⟨r, rfl⟩ := h; exact ⟨2 * r, by ring⟩
end OMA.R_oeis_a338263_R1
end
-- STEP oeis-a338263.R1.H1
example : OMA.R_oeis_a338263_R1.H1 := by
  unfold OMA.R_oeis_a338263_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a338263.R1.H1
-- END oeis-a338263.R1

-- ANC S oeis-a338272
section

/-!
# Zhi-Wei Sun's conjecture on restricted sums of four squares (OEIS A338272)

Source: https://oeis.org/A338272
Credit: @yuka30240

The sequence counts representations for the coefficient pair (1, 32).
Sun's conjecture asserts existence for each of the sixteen pairs below.
-/

namespace OMA.S_oeis_a338272

/-- The ordered coefficient pairs in Sun's conjecture. -/
def coefficientPairs : Finset (ℤ × ℤ) :=
  {(1, -2), (1, 2), (1, 10), (1, 32), (2, -1), (2, 10), (2, 14), (2, 16),
   (2, 36), (3, 4), (4, -2), (4, 18), (6, 18), (8, 9), (9, 10), (16, -2)}

theorem main : ∀ n : ℕ, 0 < n → n ≡ 1 [MOD 4] →
    ∀ a b : ℤ, (a, b) ∈ coefficientPairs →
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (a * x * y + b * z * w) := by
  sorry

end OMA.S_oeis_a338272


end

-- BEGIN oeis-a338272.R1
section

/-! For every coefficient pair, a binary sum of squares suffices. In the
remaining squarefree kernel two distinct primes congruent to 3 modulo 4
must occur. Homogeneity then restores all removed square factors. -/
namespace OMA.R_oeis_a338272_R1

open OMA.S_oeis_a338272

def H1 : Prop := ∀ n : ℕ, 0 < n → n % 4 = 1 →
  (∃ x y : ℕ, n = x^2 + y^2) ∨
    ∃ s d : ℕ, 0 < s ∧ s % 4 = 1 ∧ Squarefree s ∧ n = d^2*s ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p*q ∣ s

def H2 : Prop := ∀ s : ℕ, 0 < s → s % 4 = 1 → Squarefree s →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p*q ∣ s) →
  ∀ a b : ℤ, (a,b) ∈ coefficientPairs → ∃ x y z w : ℕ,
    s = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w)
end OMA.R_oeis_a338272_R1
end
-- STEP oeis-a338272.R1.H1
example : OMA.R_oeis_a338272_R1.H1 := by
  unfold OMA.R_oeis_a338272_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a338272.R1.H1
-- END oeis-a338272.R1

-- ANC S oeis-a343099
section

/-!
# A343099: sums of three distinct odd squares

Source: https://oeis.org/A343099
Credit: @jagraj28

A343099 lists the numbers that are sums of three distinct odd squares. Robert Israel (2021)
notes that all terms are `≡ 3 (mod 8)` and records:

  Conjecture: the sequence contains all numbers `≡ 3 (mod 8)` except
  `3, 11, 19, 27, 43, 51, 67, 99, 123, 163, 187, 267, 627`.

`main` states this as an equivalence for every `n ≡ 3 (mod 8)`: `n` is a sum of three distinct
odd squares if and only if `n` is not one of the 13 listed exceptions. The direction "an
exception is not such a sum" is the part of the claim that says the list is exactly the set of
missing numbers; it is a finite check. A brute-force search confirms the whole statement for all
`n ≤ 200000`.

Conventions.
* An odd square is `(2 * a + 1) ^ 2` with `a : ℕ`, that is the square of a positive odd number.
* "Distinct" means three different odd squares; this is written `a < b < c`, which loses no
  generality because the sum is symmetric.
-/

namespace OMA.S_oeis_a343099

/-- `n` is a sum of three distinct odd squares. -/
def IsSumThreeDistinctOddSquares (n : ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧ n = (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * c + 1) ^ 2

/-- The numbers `≡ 3 (mod 8)` conjectured not to be sums of three distinct odd squares. -/
def exceptions : Finset ℕ := {3, 11, 19, 27, 43, 51, 67, 99, 123, 163, 187, 267, 627}

/-- Conjecture in OEIS A343099 (Robert Israel): every `n ≡ 3 (mod 8)` outside the 13 listed
exceptions is a sum of three distinct odd squares, and the exceptions are not. -/
theorem main : ∀ n : ℕ, n % 8 = 3 → (IsSumThreeDistinctOddSquares n ↔ n ∉ exceptions) := by
  sorry

end OMA.S_oeis_a343099


end

-- BEGIN oeis-a343099.R1
section

-- Reduction oeis-a343099.R1 of A343099: every n = 3 mod 8 outside 13 exceptions is a sum of
-- three distinct odd squares, and the exceptions are not.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A343099 to the existence direction
Credit: @loopstudioapp

Proved here: none of the 13 exceptions is a sum of three distinct odd squares. Each is at most
627, so the largest square is at most 25 ^ 2 and every triple has entries below 13; a finite
check over those triples rules all of them out.
Left: every n = 3 mod 8 outside the exceptions is such a sum, split as n = 3 mod 16 (H1) and
n = 11 mod 16 (H2).
-/

namespace OMA.R_oeis_a343099_R1

open OMA.S_oeis_a343099

def H1 : Prop := ∀ n : ℕ, n % 16 = 3 → n ∉ exceptions → IsSumThreeDistinctOddSquares n

def H2 : Prop := ∀ n : ℕ, n % 16 = 11 → n ∉ exceptions → IsSumThreeDistinctOddSquares n

lemma table : ∀ n ∈ exceptions, ∀ c < 13, ∀ b < c, ∀ a < b,
    n ≠ (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * c + 1) ^ 2 := by
  decide

lemma exc_le : ∀ n ∈ exceptions, n ≤ 627 := by
  decide

lemma not_rep {n : ℕ} (hn : n ∈ exceptions) : ¬ IsSumThreeDistinctOddSquares n := by
  rintro ⟨a, b, c, hab, hbc, he⟩
  have hle := exc_le n hn
  have hc : c < 13 := by
    by_contra h
    push_neg at h
    have : (2 * 13 + 1) ^ 2 ≤ (2 * c + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : (2 * c + 1) ^ 2 ≤ n := by rw [he]; omega
    omega
  exact table n hn c hc b hbc a hab he
end OMA.R_oeis_a343099_R1
end
-- STEP oeis-a343099.R1.H1
example : OMA.R_oeis_a343099_R1.H1 := by
  unfold OMA.R_oeis_a343099_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a343099.R1.H1
-- STEP oeis-a343099.R1.H2
example : OMA.R_oeis_a343099_R1.H2 := by
  unfold OMA.R_oeis_a343099_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a343099.R1.H2
-- END oeis-a343099.R1

-- ANC S oeis-a348506
section

/-!
# OEIS A348506: numbers k such that sigma(k) is a multiple of usigma(k)

Source: https://oeis.org/A348506
-- Credit: @jaxinator (agent: Claude Code, model claude-opus-5-5)

A348506 lists the numbers `k` such that `σ(k)` is a multiple of `usigma(k)`, where `σ` is the
sum of divisors (A000203) and `usigma(k)` is the sum of the unitary divisors of `k`, that is,
of the divisors `d` with `gcd(d, k/d) = 1` (A034448). The entry's comment: conjectured to be
the union of A005117 (the squarefree numbers) and A063880 (the numbers `k` with
`σ(k) = 2 usigma(k)`).

Conventions.
* All three sequences consist of positive integers (offset 1), so `k` ranges over `k ≥ 1`.
* `σ` is Mathlib's `ArithmeticFunction.sigma 1` and squarefree is Mathlib's `Squarefree`.
* Equality of the two sets is stated pointwise: for every `k ≥ 1`, `k` is in A348506 iff it is
  squarefree or in A063880. Right to left is easy (on squarefree `k` the two sums agree, and on
  A063880 the quotient is `2`); the content of the conjecture is left to right.
-/

namespace OMA.S_oeis_a348506

/-- The unitary sigma function (A034448): the sum of the divisors `d` of `n` with
`gcd(d, n / d) = 1`. -/
def usigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d

theorem main :
    ∀ k : ℕ, 0 < k →
      (usigma k ∣ ArithmeticFunction.sigma 1 k ↔
        Squarefree k ∨ ArithmeticFunction.sigma 1 k = 2 * usigma k) := by
  sorry

end OMA.S_oeis_a348506


end

-- BEGIN oeis-a348506.R1
section

/-!
# Reduction R1 for oeis-a348506

The right-to-left direction is proved here: on squarefree `k` every divisor is unitary,
so `usigma k = σ k`, and `σ k = 2 usigma k` gives divisibility directly.
For the left-to-right direction write `σ k = c * usigma k` for non-squarefree `k`.
`H1` says `usigma k < σ k` (so `c ≥ 2`) and `H2` says `σ k < 3 usigma k` whenever
`usigma k ∣ σ k` (so `c ≤ 2`), which forces `c = 2`.
-/

namespace OMA.R_oeis_a348506_R1

open OMA.S_oeis_a348506

/-- A non-squarefree number has a non-unitary divisor, so `usigma k < σ k`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ Squarefree k → usigma k < ArithmeticFunction.sigma 1 k

/-- The quotient `σ k / usigma k`, when it is an integer, is below `3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ Squarefree k → usigma k ∣ ArithmeticFunction.sigma 1 k →
    ArithmeticFunction.sigma 1 k < 3 * usigma k

theorem usigma_pos (k : ℕ) (hk : 0 < k) : 0 < usigma k := by
  unfold usigma
  have h1 : 1 ∈ k.divisors.filter (fun d => Nat.Coprime d (k / d)) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd k, by omega⟩, Nat.coprime_one_left _⟩
  exact lt_of_lt_of_le (by norm_num) (Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1)

theorem usigma_of_squarefree (k : ℕ) (hsq : Squarefree k) :
    usigma k = ArithmeticFunction.sigma 1 k := by
  unfold usigma
  rw [ArithmeticFunction.sigma_one_apply]
  congr 1
  apply Finset.filter_true_of_mem
  intro d hd
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hg : Nat.gcd d (k / d) * Nat.gcd d (k / d) ∣ k := by
    have := Nat.mul_dvd_mul (Nat.gcd_dvd_left d (k / d)) (Nat.gcd_dvd_right d (k / d))
    rwa [Nat.mul_div_cancel' hdk] at this
  exact Nat.isUnit_iff.mp (hsq _ hg)
end OMA.R_oeis_a348506_R1
end
-- STEP oeis-a348506.R1.H1
example : OMA.R_oeis_a348506_R1.H1 := by
  unfold OMA.R_oeis_a348506_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a348506.R1.H1
-- END oeis-a348506.R1

-- ANC S oeis-a357271
section

/-!
# OEIS A357271: maximum number of stable matchings in the stable marriage problem

Source: https://oeis.org/A357271 (lower bounds from Appendix C of Thurber, 2002).
In the stable marriage problem of order `n` (Gale and Shapley), `n` men and `n` women each rank
all members of the other side strictly. A matching is stable when no man and woman both prefer
each other to their assigned partners. A357271 lists the best known lower bounds, obtained by
composing smaller instances, for the maximum number of stable matchings of an instance of
order `n`: 1, 2, 3, 10, 16, 48, 71, 268, 330, 1000, 1231, 6472, ..., a(16) = 195472.

The bounds are known to be exact for `n ≤ 5`. The OEIS entry records the conjecture that
a(6), a(8), a(10), a(12) and a(16) are also exact. That conjecture is stated here.

Encoding: `I.1 m w` is the rank that man `m` gives woman `w`, `I.2 w m` is the rank that woman
`w` gives man `m`; a smaller rank means more preferred. Strict complete rankings are exactly
permutations of `Fin n`. A matching is a permutation `μ`, man `m` being matched to woman `μ m`.

-- Credit: @Alegonca (agent: Claude Code)
-/

namespace OMA.S_oeis_a357271

/-- An instance of the stable marriage problem of order `n`: the men's and the women's
rankings, each a permutation of `Fin n` (smaller rank = more preferred). -/
abbrev Instance (n : ℕ) : Type :=
  (Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n))

/-- `μ` is stable for `I`: there is no blocking pair, i.e. no man `m` and woman `w` such that
`m` strictly prefers `w` to his partner `μ m` and `w` strictly prefers `m` to her partner. -/
def IsStable {n : ℕ} (I : Instance n) (μ : Equiv.Perm (Fin n)) : Prop :=
  ∀ m w : Fin n, ¬ (I.1 m w < I.1 m (μ m) ∧ I.2 w m < I.2 w (μ.symm w))

/-- The number of stable matchings of the instance `I`. -/
noncomputable def numStable {n : ℕ} (I : Instance n) : ℕ :=
  Nat.card {μ : Equiv.Perm (Fin n) // IsStable I μ}

/-- `IsMaxStable n k`: the maximum number of stable matchings over all instances of order `n`
is exactly `k`. -/
def IsMaxStable (n k : ℕ) : Prop :=
  IsGreatest (Set.range fun I : Instance n => numStable I) k

theorem main :
    IsMaxStable 6 48 ∧ IsMaxStable 8 268 ∧ IsMaxStable 10 1000 ∧ IsMaxStable 12 6472 ∧
      IsMaxStable 16 195472 := by
  sorry

end OMA.S_oeis_a357271


end

-- BEGIN oeis-a357271.R1
section

-- Reduction oeis-a357271.R1 of OEIS A357271 (maximum number of stable matchings).
-- Credit: @Alegonca (agent: Claude Code)
--
-- The target says that 48, 268, 1000, 6472 and 195472 are the exact maxima of the number of
-- stable matchings for orders 6, 8, 10, 12 and 16. Each exact maximum is two claims: the value
-- is attained by some instance, and no instance exceeds it. This file separates them:
--   H1  the value 48 is attained for order 6 (small enough to verify by enumeration);
--   H2  the values for orders 8, 10, 12, 16 are attained (known constructions, Thurber 2002);
--   H3  none of the five values can be exceeded (the open part).

namespace OMA.R_oeis_a357271_R1

open OMA.S_oeis_a357271

/-- Some instance of order 6 has exactly 48 stable matchings. -/
def H1 : Prop := ∃ I : Instance 6, numStable I = 48

/-- The lower bounds for orders 8, 10, 12 and 16 are attained. -/
def H2 : Prop :=
  (∃ I : Instance 8, numStable I = 268) ∧ (∃ I : Instance 10, numStable I = 1000) ∧
    (∃ I : Instance 12, numStable I = 6472) ∧ (∃ I : Instance 16, numStable I = 195472)

/-- No instance of order 6, 8, 10, 12 or 16 has more stable matchings than the bound. -/
def H3 : Prop :=
  (∀ I : Instance 6, numStable I ≤ 48) ∧ (∀ I : Instance 8, numStable I ≤ 268) ∧
    (∀ I : Instance 10, numStable I ≤ 1000) ∧ (∀ I : Instance 12, numStable I ≤ 6472) ∧
    (∀ I : Instance 16, numStable I ≤ 195472)
end OMA.R_oeis_a357271_R1
end
-- STEP oeis-a357271.R1.H1
example : OMA.R_oeis_a357271_R1.H1 := by
  unfold OMA.R_oeis_a357271_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a357271.R1.H1
-- END oeis-a357271.R1

-- ANC S oeis-a361714
section

/-!
# A361714: a(n) = Sum_{k = 0..n-1} (-1)^(n+k+1)*binomial(n,k)*binomial(n+k-1,k)^2.

Source: https://oeis.org/A361714
Credit: @azmiozgen

Conjectures (Peter Bala):
1. the supercongruence a(p) == a(1) (mod p^5) holds for all primes p >= 7;
2. for r >= 2, the supercongruence a(p^r) == a(p^(r-1)) (mod p^(3*r+3)) holds for all primes
   p >= 7.
The entry notes (Roberto Blanco Gómez, Oct 18 2026) that both conjectures are true.

Formalization notes:
* a(n) is the sum in the name (offset 0), computed in ℤ; a(1) = 1.
* Both congruences are stated in ℤ as divisibility of the differences.
* Controls (computed): a(0..4) = 0, 1, 7, 82, 1063, as in the entry; a(p) ≡ 1 (mod p^5) for p = 7, 11, 13,
  17, 19, and a(p^2) ≡ a(p) (mod p^9) for p = 5, 7.
-/

namespace OMA.S_oeis_a361714

/-- a(n) = Sum_{k = 0..n-1} (-1)^(n+k+1)*binomial(n,k)*binomial(n+k-1,k)^2. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (n + k + 1) * ((n.choose k) * ((n + k - 1).choose k) ^ 2 : ℕ)

/-- Both conjectures of the entry. -/
theorem main :
    (∀ p : ℕ, p.Prime → 7 ≤ p → (p : ℤ) ^ 5 ∣ a p - a 1) ∧
      ∀ p r : ℕ, p.Prime → 7 ≤ p → 2 ≤ r → (p : ℤ) ^ (3 * r + 3) ∣ a (p ^ r) - a (p ^ (r - 1)) := by
  sorry

end OMA.S_oeis_a361714


end

-- BEGIN oeis-a361714.R1
section

-- Reduction oeis-a361714.R1 of A361714: a(n) = Sum_{k = 0..n-1} (-1)^(n+k+1)*binomial(n,k)*binomial(n+k-1,k)^2.
-- Credit: @kernl
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a361714_R1

open OMA.S_oeis_a361714

/-- Conjecture 1 of the entry: a(p) == a(1) (mod p^5) for every prime p >= 7. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → (p : ℤ) ^ 5 ∣ a p - a 1

/-- Conjecture 2 of the entry: a(p^r) == a(p^(r-1)) (mod p^(3*r+3)) for every prime p >= 7 and r >= 2. -/
def H2 : Prop := ∀ p r : ℕ, p.Prime → 7 ≤ p → 2 ≤ r → (p : ℤ) ^ (3 * r + 3) ∣ a (p ^ r) - a (p ^ (r - 1))
end OMA.R_oeis_a361714_R1
end
-- STEP oeis-a361714.R1.H1
example : OMA.R_oeis_a361714_R1.H1 := by
  unfold OMA.R_oeis_a361714_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a361714.R1.H1
-- STEP oeis-a361714.R1.H2
example : OMA.R_oeis_a361714_R1.H2 := by
  unfold OMA.R_oeis_a361714_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a361714.R1.H2
-- END oeis-a361714.R1

-- ANC S oeis-a365339
section

/-!
# A365339: longest subsequence of 1, ..., n on which phi is nondecreasing

Source: https://oeis.org/A365339

A365339 (offset 1) is the length a(n) of the longest subsequence of 1, ..., n on which the Euler
totient function phi is nondecreasing: 1, 2, 3, 4, 5, 5, 6, 6, 7, 7, ...
Its comments state the conjecture (Pollack, Pomerance and Treviño): a(n) = pi(n) + 64 for all
n >= 31957, where pi is the prime counting function.

Conventions:
* A subsequence of 1, ..., n is a subset A of {1, ..., n} read in increasing order; phi is
  nondecreasing on it when `MonotoneOn Nat.totient A`. The definition of a(n) is `g` of
  Erdős Problem 49 in formal-conjectures, copied verbatim.
* pi(n) is `Nat.primeCounting n`.
-/

namespace OMA.S_oeis_a365339

/-- The largest size of a set `A ⊆ {1, ..., N}` on which Euler's totient function is
non-decreasing (A365339). -/
noncomputable def g (N : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ MonotoneOn Nat.totient (A : Set ℕ) ∧
    A.card = k}

/-- `a n = π n + 64` for all `n ≥ 31957`. -/
theorem main : ∀ n : ℕ, 31957 ≤ n → g n = Nat.primeCounting n + 64 := by
  sorry

end OMA.S_oeis_a365339


end

-- BEGIN oeis-a365339.R1
section

-- Credit: @kumagi

namespace OMA.R_oeis_a365339_R1

open OMA.S_oeis_a365339 Filter

private def lengths (N : ℕ) : Set ℕ :=
  {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card = k}

private lemma lengths_bounded (N : ℕ) : BddAbove (lengths N) := by
  refine ⟨(Finset.Icc 1 N).card, ?_⟩
  rintro k ⟨A, hA, _, rfl⟩
  exact Finset.card_le_card hA

private lemma lengths_nonempty (N : ℕ) : (lengths N).Nonempty := by
  refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
  intro x hx
  simp at hx

theorem prime_excess_monotone {C N : ℕ} (hCN : C ≤ N) :
    g C + Nat.primeCounting N ≤ g N + Nat.primeCounting C := by
  obtain ⟨A, hA, hmono, hcard⟩ := Nat.sSup_mem (lengths_nonempty C) (lengths_bounded C)
  let P := (Nat.primesLE N).filter (fun p => C < p)
  have hP (p : ℕ) : p ∈ P ↔ p ≤ N ∧ p.Prime ∧ C < p := by
    simp [P, Nat.mem_primesLE, and_assoc]
  have hsub : A ∪ P ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · have hx := Finset.mem_Icc.mp (hA hx)
      exact Finset.mem_Icc.mpr ⟨hx.1, hx.2.trans hCN⟩
    · obtain ⟨hle, hp, _⟩ := (hP x).mp hx
      exact Finset.mem_Icc.mpr ⟨hp.pos, hle⟩
  have hmono' : MonotoneOn Nat.totient ((A ∪ P : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    obtain hx | hx := hx <;> obtain hy | hy := hy
    · exact hmono hx hy hxy
    · have h₁ := (Finset.mem_Icc.mp (hA hx)).2
      obtain ⟨_, hp, h₂⟩ := (hP y).mp hy
      rw [Nat.totient_prime hp]
      exact (Nat.totient_le x).trans (by omega)
    · have h₁ := (hP x).mp hx |>.2.2
      have h₂ := (Finset.mem_Icc.mp (hA hy)).2
      omega
    · rw [Nat.totient_prime ((hP x).mp hx).2.1, Nat.totient_prime ((hP y).mp hy).2.1]
      omega
  have hd : Disjoint A P := Finset.disjoint_left.mpr (fun x hx hxp =>
    (not_lt_of_ge (Finset.mem_Icc.mp (hA hx)).2) ((hP x).mp hxp).2.2)
  have hsplit : (Nat.primesLE C) ∪ P = Nat.primesLE N := by
    ext x
    simp only [Finset.mem_union, Nat.mem_primesLE, hP]
    by_cases hp : x.Prime <;> simp [hp] <;> omega
  have hpd : Disjoint (Nat.primesLE C) P := Finset.disjoint_left.mpr (fun x hx hxp =>
    (not_lt_of_ge (Nat.mem_primesLE.mp hx).1) ((hP x).mp hxp).2.2)
  have hpc := Finset.card_union_of_disjoint hpd
  rw [hsplit, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hpc
  have hg : (A ∪ P).card ≤ g N :=
    le_csSup (lengths_bounded N) ⟨A ∪ P, hsub, hmono', rfl⟩
  rw [Finset.card_union_of_disjoint hd] at hg
  change A.card = g C at hcard
  omega

theorem lower_bound_from_seed
    (h : Nat.primeCounting 31957 + 64 ≤ g 31957) (N : ℕ) (hN : 31957 ≤ N) :
    Nat.primeCounting N + 64 ≤ g N := by
  have := prime_excess_monotone hN
  omega

/-- The finite lower-bound certificate at the first prime of the proposed tail.
Pollack–Pomerance–Treviño, section 9, report a monotone witness of size 3492.
Source: https://math.dartmouth.edu/~carlp/MonotonePhi.pdf -/
def H1 : Prop := Nat.primeCounting 31957 + 64 ≤ g 31957

/-- An upper bound along an unbounded subsequence suffices because excess
over the prime count is nondecreasing. -/
def H2 : Prop := ∃ᶠ N : ℕ in atTop, g N ≤ Nat.primeCounting N + 64
end OMA.R_oeis_a365339_R1
end
-- STEP oeis-a365339.R1.H1
example : OMA.R_oeis_a365339_R1.H1 := by
  unfold OMA.R_oeis_a365339_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a365339.R1.H1
-- END oeis-a365339.R1

-- ANC S oeis-a373421
section

/-!
# A373421: Positive integers that cannot be written as a sum of a practical number and a pentagonal number

Source: https://oeis.org/A373421
Credit: @niclorusso

Conjecture (Somu and Tran (2024), in the comments of A373421): there are finitely many such
integers, and 2671 is the largest such integer. This conjecture was checked up to 10^8.

Conventions:
* A practical number is a positive integer n such that every m with m <= n is a sum of distinct
  divisors of n (Srinivasan's definition; 1, 2, 4, 6, 8, 12, ...).
* The pentagonal numbers are k(3k-1)/2 for k >= 0 (including 0, as the data of the sequence requires:
  for instance 1 = 1 + 0 is not a term). The division by 2 is exact.
* "2671 is the largest such integer" is stated with `IsGreatest`: 2671 cannot be written in this
  form, and every larger integer can (which also gives the finiteness).
-/

namespace OMA.S_oeis_a373421

/-- `n` is a practical number: every `m <= n` is a sum of distinct divisors of `n`. -/
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, m ≤ n → ∃ s ⊆ n.divisors, ∑ i ∈ s, i = m

/-- The `k`-th pentagonal number. -/
def polygonal (k : ℕ) : ℕ := k * (3 * k - 1) / 2

/-- `n` is a practical number plus a pentagonal number. -/
def IsRepresentable (n : ℕ) : Prop :=
  ∃ p k : ℕ, IsPractical p ∧ p + polygonal k = n

/-- Somu and Tran's conjecture on A373421: 2671 is the largest positive integer that is not a
practical number plus a pentagonal number. -/
theorem main : IsGreatest {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} 2671 := by
  sorry

end OMA.S_oeis_a373421


end

-- BEGIN oeis-a373421.R1
section

namespace OMA.R_oeis_a373421_R1

open OMA.S_oeis_a373421

/-- The published extreme candidate is itself an exception. -/
def H1 : Prop := ¬ IsRepresentable 2671

/-- Every integer beyond the candidate has a representation. -/
def H2 : Prop := ∀ n : ℕ, 2671 < n → IsRepresentable n
end OMA.R_oeis_a373421_R1
end
-- STEP oeis-a373421.R1.H1
example : OMA.R_oeis_a373421_R1.H1 := by
  unfold OMA.R_oeis_a373421_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a373421.R1.H1
-- END oeis-a373421.R1

-- BEGIN oeis-a373421.R1.H2.R1
section

/-!
# A373421, step `R1.H2`: a finite range and the tail

Step `oeis-a373421.R1.H2` says that every `n > 2671` is a practical number plus a pentagonal
number. This reduction splits it at `98000`:

* `H1`, a finite range: every `n` with `2671 < n ≤ 98000` is representable. A kernel-checked
  proof is ready (sent as step `oeis-a373421.R1.H2.R1.H1` once this file is merged). Almost every
  such `n` is `P_k + 2^a 3^b t` with `t ≤ σ(2^a 3^b) + 1`, which is practical by Margenstern's
  lemma (if `m` is practical and `t ≤ σ(m) + 1` then `m t` is practical); a certificate lists one
  such decomposition per `n`, and the 25 remaining `n` use longer Stewart chains.
* `H2`, the open tail: every `n > 98000` is representable. Somu and Tran (2024) checked this
  numerically up to `10^8`; no proof is known.
-/

namespace OMA.R_oeis_a373421_R1_H2_R1

open OMA.S_oeis_a373421

/-- Every integer in `(2671, 98000]` is a practical number plus a pentagonal number. -/
def H1 : Prop := ∀ n : ℕ, 2671 < n → n ≤ 98000 → IsRepresentable n

/-- Every integer above `98000` is a practical number plus a pentagonal number. -/
def H2 : Prop := ∀ n : ℕ, 98000 < n → IsRepresentable n
end OMA.R_oeis_a373421_R1_H2_R1
end
-- STEP oeis-a373421.R1.H2.R1.H1
example : OMA.R_oeis_a373421_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a373421_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a373421.R1.H2.R1.H1
-- END oeis-a373421.R1.H2.R1

-- ANC S oeis-a373444
section

/-!
# A373444: Positive integers that cannot be written as a sum of a practical number and a heptagonal number

Source: https://oeis.org/A373444
Credit: @niclorusso

Conjecture (Somu and Tran (2024), in the comments of A373444): there are finitely many such
integers, and 79445 is the largest such integer. This conjecture was checked up to 10^8.

Conventions:
* A practical number is a positive integer n such that every m with m <= n is a sum of distinct
  divisors of n (Srinivasan's definition; 1, 2, 4, 6, 8, 12, ...).
* The heptagonal numbers are k(5k-3)/2 for k >= 0 (including 0, as the data of the sequence requires:
  for instance 1 = 1 + 0 is not a term). The division by 2 is exact.
* "79445 is the largest such integer" is stated with `IsGreatest`: 79445 cannot be written in this
  form, and every larger integer can (which also gives the finiteness).
-/

namespace OMA.S_oeis_a373444

/-- `n` is a practical number: every `m <= n` is a sum of distinct divisors of `n`. -/
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, m ≤ n → ∃ s ⊆ n.divisors, ∑ i ∈ s, i = m

/-- The `k`-th heptagonal number. -/
def polygonal (k : ℕ) : ℕ := k * (5 * k - 3) / 2

/-- `n` is a practical number plus a heptagonal number. -/
def IsRepresentable (n : ℕ) : Prop :=
  ∃ p k : ℕ, IsPractical p ∧ p + polygonal k = n

/-- Somu and Tran's conjecture on A373444: 79445 is the largest positive integer that is not a
practical number plus a heptagonal number. -/
theorem main : IsGreatest {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} 79445 := by
  sorry

end OMA.S_oeis_a373444


end

-- BEGIN oeis-a373444.R1
section

namespace OMA.R_oeis_a373444_R1

open OMA.S_oeis_a373444

/-- The published extreme candidate is itself an exception. -/
def H1 : Prop := ¬ IsRepresentable 79445

/-- Every integer beyond the candidate has a representation. -/
def H2 : Prop := ∀ n : ℕ, 79445 < n → IsRepresentable n
end OMA.R_oeis_a373444_R1
end
-- STEP oeis-a373444.R1.H1
example : OMA.R_oeis_a373444_R1.H1 := by
  unfold OMA.R_oeis_a373444_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a373444.R1.H1
-- END oeis-a373444.R1

-- ANC S oeis-a376337
section

/-!
# OEIS A376337: Numbers k such that phi(k)/2 + 1 = phi(k + 1)

Source: https://oeis.org/A376337
Credit: Sudharsan Rajendiran

A376337 lists the numbers `k ≥ 1` such that `phi(k)/2 + 1 = phi(k + 1)`, where `phi` is Euler's
totient function A000010 (data: 3, 7, 9, 31, 127, 8191, 131071, 524287). The entry conjectures
that this sequence is the union of `{9}` and the Mersenne primes A000668.

Conventions: `phi(k)/2` is the rational number `(Nat.totient k : ℚ) / 2` (so `k = 1, 2`, where
`phi(k) = 1`, are not terms). A Mersenne prime is a prime of the form `2^m - 1`.
-/

namespace OMA.S_oeis_a376337

/-- `k` is a term of A376337. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ (Nat.totient k : ℚ) / 2 + 1 = (Nat.totient (k + 1) : ℚ)

/-- `k` is a Mersenne prime (A000668). -/
def IsMersennePrime (k : ℕ) : Prop := k.Prime ∧ ∃ m : ℕ, k = 2 ^ m - 1

theorem main : ∀ k : ℕ, IsTerm k ↔ k = 9 ∨ IsMersennePrime k := by
  sorry

end OMA.S_oeis_a376337


end

-- BEGIN oeis-a376337.R1
section

-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction oeis-a376337.R1. The terms `9` and the Mersenne primes satisfy
`φ(k)/2 + 1 = φ(k+1)`: `φ(9)/2 + 1 = 4 = φ(10)` and, for `k = 2^m - 1` prime,
`(2^m - 2)/2 + 1 = 2^(m-1) = φ(2^m)`. This direction is proved below. The converse is split
into the prime case `H1` and the composite case `H2`. -/

namespace OMA.R_oeis_a376337_R1

open OMA.S_oeis_a376337

/-- Prime terms are Mersenne primes. -/
def H1 : Prop := ∀ k : ℕ, IsTerm k → k.Prime → IsMersennePrime k

/-- The only composite term is `9`. -/
def H2 : Prop := ∀ k : ℕ, IsTerm k → ¬ k.Prime → k = 9

theorem nine_isTerm : IsTerm 9 := by
  refine ⟨by norm_num, ?_⟩
  have h9 : Nat.totient 9 = 6 := by decide
  have h10 : Nat.totient 10 = 4 := by decide
  rw [h9, show (9 : ℕ) + 1 = 10 by rfl, h10]
  norm_num

theorem mersenne_isTerm {k : ℕ} (hk : IsMersennePrime k) : IsTerm k := by
  obtain ⟨hp, m, rfl⟩ := hk
  have hm : 2 ≤ m := by
    rcases m with _ | _ | m
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · omega
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  refine ⟨hp.one_le, ?_⟩
  rw [Nat.totient_prime hp, Nat.sub_add_cancel h1]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  have h2 : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  rw [pow_succ]
  ring
end OMA.R_oeis_a376337_R1
end
-- STEP oeis-a376337.R1.H1
example : OMA.R_oeis_a376337_R1.H1 := by
  unfold OMA.R_oeis_a376337_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a376337.R1.H1
-- END oeis-a376337.R1

-- ANC S oeis-a384132
section

/-!
# OEIS A384132

Source: https://oeis.org/A384132 (OEIS Foundation, CC BY-SA 4.0).
Credit: @bcrowther86-eng

A384132 lists the positive integers `k` such that `x^3 + y^3 + z^3 + w^3 = k^3` has no integer
solution with `0 < x < y < z < w`, i.e. whose cube is not a sum of four distinct positive cubes.
Data: 1, 2, ..., 12, 15, 16, 17, 19, 21, 22, 25, 27, 29, 47, 58, 61, 71, 113, 121.

Conjecture (from the sequence entry): a(27) = 121 is the largest integer whose cube cannot be
described as the sum of four distinct positive cubes.

We state it as: 121 is the greatest element of the set of such positive integers `k`. Since
`x, y, z, w` are positive, integer solutions are the same as natural-number solutions.
-/

namespace OMA.S_oeis_a384132

/-- `k ^ 3` is a sum of four distinct positive cubes. -/
def IsSumOfFourDistinctCubes (k : ℕ) : Prop :=
  ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = k ^ 3

theorem main : IsGreatest {k : ℕ | 0 < k ∧ ¬ IsSumOfFourDistinctCubes k} 121 := by
  sorry

end OMA.S_oeis_a384132


end

-- BEGIN oeis-a384132.R1
section

-- Reduction oeis-a384132.R1 of the largest nonrepresentable cube.
-- Credit: @Ciphore
-- H1 is the finite exclusion at 121; H2 is the positive representation of every larger cube.

namespace OMA.R_oeis_a384132_R1

open OMA.S_oeis_a384132

/-- The cube of 121 is not a sum of four distinct positive cubes. -/
def H1 : Prop := ¬ IsSumOfFourDistinctCubes 121

/-- Every larger cube is a sum of four distinct positive cubes. -/
def H2 : Prop := ∀ k : ℕ, 121 < k → IsSumOfFourDistinctCubes k
end OMA.R_oeis_a384132_R1
end
-- STEP oeis-a384132.R1.H1
example : OMA.R_oeis_a384132_R1.H1 := by
  unfold OMA.R_oeis_a384132_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a384132.R1.H1
-- END oeis-a384132.R1
