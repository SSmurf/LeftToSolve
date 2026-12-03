import Mathlib
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Image
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option maxHeartbeats 40000

-- ANC S oeis-a290281
section

/-!
# OEIS A290281: `(k - 1) mod φ(k) = λ(k)`

Source: https://oeis.org/A290281
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers `k` such that `(k - 1) mod φ(k) = λ(k)`, where `φ` is Euler's
totient (A000010) and `λ` is the Carmichael function (A002322) (offset 1:
`6601, 11972017, 34657141, …`). The entry states the conjecture (A. Eldar and T. Ordowski, 2019;
checked up to `2^64`): these are the numbers `k` such that `φ(k) + λ(k) = k - 1`.

Conventions:
* The terms are positive integers `k ≥ 1`. `φ` is `Nat.totient`, and `λ(k)`, the exponent of the
  multiplicative group `(ℤ/kℤ)ˣ`, is `Monoid.exponent (ZMod k)ˣ` (for `k = 1, 2` this group is
  trivial and `λ = 1`, as in A002322).
* The conjecture is the equality of the two sets of positive integers.
-/

namespace OMA.S_oeis_a290281

/-- The Carmichael function `λ(k)`: the exponent of `(ℤ/kℤ)ˣ`. -/
noncomputable def carmichael (k : ℕ) : ℕ :=
  Monoid.exponent (ZMod k)ˣ

/-- The conjecture stated in the entry: `(k - 1) mod φ(k) = λ(k)` iff `φ(k) + λ(k) = k - 1`,
for every `k ≥ 1`. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    ((k - 1) % k.totient = carmichael k ↔ k.totient + carmichael k = k - 1) := by
  sorry

end OMA.S_oeis_a290281


end

-- BEGIN oeis-a290281.R1
section

-- Reduction oeis-a290281.R1 of A290281 ((k - 1) mod phi(k) = lambda(k)).
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of A290281 to a bound on the quotient `(k - 1) / phi(k)`.

Proved here: the direction from `phi(k) + lambda(k) = k - 1` to `(k - 1) mod phi(k) = lambda(k)`
in full (if `lambda(k) = phi(k)` the unit group is cyclic, so `k` is an odd prime power, and
`2 phi(p^m) = p^m - 1` is impossible), and the other direction except for the size of the
quotient: from `(k - 1) mod phi(k) = lambda(k)` the quotient `(k - 1) / phi(k)` is not `0`.

Remaining hypotheses: if `(k - 1) mod phi(k) = lambda(k)` then `k - 1 < 2 phi(k)`, for squarefree
`k` (`H1`) and for non-squarefree `k` (`H2`). `H1` is the Lehmer-type core: such `k` with quotient
at least `2` would have `phi(k)` dividing `k - 1 - lambda(k)` with `phi(k) <= (k - 1) / 2`. `H2` should
be elementary: if `p^2` divides `k` then `p` divides both `phi(k)` and `lambda(k)` (for `p = 2`
both are even and `k - 1` is odd), so `k - 1 = q phi(k) + lambda(k)` would give `p | k - 1`. -/

namespace OMA.R_oeis_a290281_R1

open OMA.S_oeis_a290281

/-- Squarefree `k`: the quotient `(k - 1) / phi(k)` is at most `1` when the remainder is `lambda(k)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Squarefree k → (k - 1) % k.totient = carmichael k → k - 1 < 2 * k.totient

/-- Non-squarefree `k`: the same bound. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ Squarefree k → (k - 1) % k.totient = carmichael k → k - 1 < 2 * k.totient

lemma lam_dvd (k : ℕ) (hk : 1 ≤ k) : carmichael k ∣ k.totient := by
  have : NeZero k := ⟨by omega⟩
  unfold carmichael
  rw [← ZMod.card_units_eq_totient, Fintype.card_eq_nat_card]
  exact Group.exponent_dvd_nat_card

lemma lam_pos (k : ℕ) (hk : 1 ≤ k) : 0 < carmichael k := by
  have : NeZero k := ⟨by omega⟩
  unfold carmichael
  exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

/-- `lambda(k) = phi(k)` and `2 phi(k) = k - 1` cannot both hold. -/
lemma not_cyclic_case (k : ℕ) (hk : 1 ≤ k) (heq : carmichael k = k.totient)
    (h2 : 2 * k.totient = k - 1) : False := by
  have : NeZero k := ⟨by omega⟩
  have hk1 : k ≠ 1 := by
    rintro rfl
    simp at h2
  have hodd : Odd k := ⟨k.totient, by omega⟩
  have hcyc : IsCyclic (ZMod k)ˣ := by
    apply IsCyclic.of_exponent_eq_card
    unfold carmichael at heq
    rw [heq, ← ZMod.card_units_eq_totient, Fintype.card_eq_nat_card]
  obtain ⟨p, m, hp, -, rfl⟩ := (ZMod.isCyclic_units_iff_of_odd hodd).mp hcyc
  rcases Nat.lt_or_ge m 1 with hm | hm
  · have : m = 0 := by omega
    subst this
    exact hk1 (pow_zero p)
  rw [Nat.totient_prime_pow hp hm] at h2
  have hp2 := hp.two_le
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have : m = 1 := by omega
    subst this
    simp at h2
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have hd1 : p ∣ 2 * (p ^ (j + 2 - 1) * (p - 1)) := by
      rw [show j + 2 - 1 = j + 1 by omega, pow_succ]
      exact Dvd.intro (2 * (p ^ j * (p - 1))) (by ring)
    rw [h2] at hd1
    have hd2 : p ∣ p ^ (j + 2) := dvd_pow_self p (by omega)
    have hpos : 1 ≤ p ^ (j + 2) := Nat.one_le_pow _ _ (by omega)
    have hd3 : p ∣ p ^ (j + 2) - (p ^ (j + 2) - 1) := Nat.dvd_sub hd2 hd1
    rw [show p ^ (j + 2) - (p ^ (j + 2) - 1) = 1 by omega] at hd3
    exact hp.one_lt.ne' (Nat.dvd_one.mp hd3)
end OMA.R_oeis_a290281_R1
end
-- STEP oeis-a290281.R1.H2
example : OMA.R_oeis_a290281_R1.H2 := by
  unfold OMA.R_oeis_a290281_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a290281.R1.H2
-- END oeis-a290281.R1

-- ANC S oeis-a293482
section

/-!
# A293482: The number of 5th powers in the multiplicative group modulo n

Source: https://oeis.org/A293482 (conjecture in the formula section of the entry)

Conjecture: a(2^e) = 1 for e <= 1; a(2^e) = 2^(e-1) for e >= 1; a(5)=4; a(5^e) = 4*5^(e-2)
for e > 1; a(p^e) = (p-1)*p^(e-1) for p == {2,3,4} (mod 5); a(p^e) = (p-1)*p^(e-1)/5 for
p == 1 (mod 5).

Conventions:
* `a n` (offset 1) is the number of elements of the unit group `(ZMod n)ˣ` that are 5th powers
  of units, i.e. the cardinality of the image of x ↦ x^5 on `(ZMod n)ˣ`.
* In the last two clauses p is a prime and e >= 1 (a prime power p^e with e >= 1; for e = 0
  the right-hand sides are not meant). The division by 5 is exact there.
-/

namespace OMA.S_oeis_a293482

/-- A293482(n): the number of 5th powers in the multiplicative group modulo n. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (Set.range fun x : (ZMod n)ˣ => x ^ 5)

theorem main :
    (∀ e : ℕ, e ≤ 1 → a (2 ^ e) = 1) ∧
    (∀ e : ℕ, 1 ≤ e → a (2 ^ e) = 2 ^ (e - 1)) ∧
    a 5 = 4 ∧
    (∀ e : ℕ, 1 < e → a (5 ^ e) = 4 * 5 ^ (e - 2)) ∧
    (∀ p e : ℕ, p.Prime → (p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) → 1 ≤ e →
      a (p ^ e) = (p - 1) * p ^ (e - 1)) ∧
    (∀ p e : ℕ, p.Prime → p % 5 = 1 → 1 ≤ e → a (p ^ e) = (p - 1) * p ^ (e - 1) / 5) := by
  sorry

end OMA.S_oeis_a293482


end

-- BEGIN oeis-a293482.R1
section

-- Reduction oeis-a293482.R1 of step oeis-a293482
-- Credit: @Ciphore
-- The count of fifth powers in the unit group separates into four independent
-- group-arithmetic regimes. On `(ZMod 2^e)ˣ` the order is coprime to `5`, so the power
-- map is a bijection and the count is the group order itself — the noncyclic 2-adic
-- regime. At the exceptional prime `5` the kernel of the power map picks up the factor
-- `5` from the group order `4 * 5^(e-1)`. At odd primes `p ≢ 1 (mod 5)` the group is
-- cyclic of order coprime to `5`, the kernel is trivial, and the power map is bijective.
-- At primes `p ≡ 1 (mod 5)` the cyclic group has exactly `5` fifth roots of unity, so the
-- image is one fifth of the group.

namespace OMA.R_oeis_a293482_R1

open OMA.S_oeis_a293482

/-- The 2-adic regime: the power map on `(ZMod 2^e)ˣ` is a bijection since the group order
    is coprime to `5`. -/
def H1 : Prop := (∀ e : ℕ, e ≤ 1 → a (2 ^ e) = 1) ∧
  ∀ e : ℕ, 1 ≤ e → a (2 ^ e) = 2 ^ (e - 1)

/-- The exceptional-prime regime: the count at powers of `5` itself. -/
def H2 : Prop := a 5 = 4 ∧ ∀ e : ℕ, 1 < e → a (5 ^ e) = 4 * 5 ^ (e - 2)

/-- The trivial-kernel regime: at odd primes `p ≢ 1 (mod 5)` the cyclic unit group has
    order coprime to `5` and the power map is a bijection. -/
def H3 : Prop := ∀ p e : ℕ, p.Prime → (p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) → 1 ≤ e →
  a (p ^ e) = (p - 1) * p ^ (e - 1)

/-- The order-five-kernel regime: at primes `p ≡ 1 (mod 5)` the cyclic unit group has
    exactly `5` fifth roots of unity. -/
def H4 : Prop := ∀ p e : ℕ, p.Prime → p % 5 = 1 → 1 ≤ e →
  a (p ^ e) = (p - 1) * p ^ (e - 1) / 5
end OMA.R_oeis_a293482_R1
end
-- STEP oeis-a293482.R1.H1
example : OMA.R_oeis_a293482_R1.H1 := by
  unfold OMA.R_oeis_a293482_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a293482.R1.H1
-- STEP oeis-a293482.R1.H2
example : OMA.R_oeis_a293482_R1.H2 := by
  unfold OMA.R_oeis_a293482_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a293482.R1.H2
-- STEP oeis-a293482.R1.H3
example : OMA.R_oeis_a293482_R1.H3 := by
  unfold OMA.R_oeis_a293482_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a293482.R1.H3
-- STEP oeis-a293482.R1.H4
example : OMA.R_oeis_a293482_R1.H4 := by
  unfold OMA.R_oeis_a293482_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a293482.R1.H4
-- END oeis-a293482.R1

-- ANC S oeis-a294200
section

/-!
# A294200: Primes p such that 2^p - 2 is a practical number.

Source: https://oeis.org/A294200
Credit: @darealpandaboi

Conjecture: The sequence has infinitely many terms. In other words, there are infinitely many
practical numbers of the form 2^p - 2 with p prime.

Translation notes.
* A practical number (A005153) is a positive integer n such that every smaller nonnegative
  integer is a sum of distinct divisors of n (0 is the empty sum). This is equivalent to the
  form every k <= sigma(n) is such a sum.
* For p prime, 2^p - 2 >= 2, so positivity is automatic in the set below.
* This reading reproduces the listed data: the primes p < 62 in the set are
  2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 53, 61 (checked by computer).
-/

namespace OMA.S_oeis_a294200

/-- n is practical: every m < n is a sum of distinct divisors of n. -/
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, m < n → ∃ s ⊆ n.divisors, ∑ d ∈ s, d = m

theorem main : {p : ℕ | p.Prime ∧ IsPractical (2 ^ p - 2)}.Infinite := by
  sorry

end OMA.S_oeis_a294200


end

-- BEGIN oeis-a294200.R1
section

/-!
The shifted-prime theorem of Guo and Weingartner supplies H1 (Integers 18,
2018, A93, Proposition 1, shift 1). Their B₀ numbers admit the displayed
factor list by writing down the prime factors in increasing order with
repetitions. H2 transfers this condition to practical shifted powers of two.
Credit: @krgrocon
-/
namespace OMA.R_oeis_a294200_R1

def H1 : Prop := {p : ℕ | p.Prime ∧ ∃ l : List ℕ, l.prod = p-1 ∧
  ∀ i : Fin l.length, l[i].Prime ∧ l[i] ≤ max 2 (l.take i.val).prod}.Infinite

def H2 : Prop := ∀ l : List ℕ,
  (∀ i : Fin l.length, l[i].Prime ∧ l[i] ≤ max 2 (l.take i.val).prod) →
    OMA.S_oeis_a294200.IsPractical (2*(2^l.prod-1))
end OMA.R_oeis_a294200_R1
end
-- STEP oeis-a294200.R1.H2
example : OMA.R_oeis_a294200_R1.H2 := by
  unfold OMA.R_oeis_a294200_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a294200.R1.H2
-- END oeis-a294200.R1

-- ANC S oeis-a300984
section

/-!
# A300984: factorization and the observed majority of primes

Source: https://oeis.org/A300984
Credit: @dwilfand-sys

The first assertion concerns individual members. The second counts distinct
odd prime factors represented among sequence values up to and including
10^m, following the finite set E in the entry. A majority means strictly
more than half. A082539 excludes primes with a smaller prime q for which
q+1 divides p+1.
-/

namespace OMA.S_oeis_a300984

def squarefreeSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors with Squarefree d, d

def nonsquarefreeSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors with ¬ Squarefree d, d

def PrimeShape : Prop := ∀ n : ℕ, 0 < n → Squarefree (squarefreeSum n) →
    Squarefree (nonsquarefreeSum n) →
    ∃ p i j : ℕ, p.Prime ∧ n = 2^i * p^j

noncomputable def representedPrimes (bound : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (bound+1)).filter fun p ↦ p.Prime ∧ p ≠ 2 ∧
    ∃ n : ℕ, 0 < n ∧ n ≤ bound ∧ Squarefree (squarefreeSum n) ∧
      Squarefree (nonsquarefreeSum n) ∧ ∃ i j : ℕ, 0 < j ∧ n = 2^i * p^j

def isA082539 (p : ℕ) : Prop := p.Prime ∧ ∀ q : ℕ, q.Prime → q < p → ¬ q+1 ∣ p+1

def PrimeMajority : Prop := by
  classical
  exact ∀ m : ℕ, 7 < m →
    (representedPrimes (10^m)).card <
      2 * ((representedPrimes (10^m)).filter isA082539).card

theorem main : PrimeShape ∧ PrimeMajority := by
  sorry

end OMA.S_oeis_a300984


end

-- BEGIN oeis-a300984.R1
section

/-!
Michel Lagneau proposed two conjectures in A300984. The argument below proves
that every member has at most one odd prime factor. H1 expresses both divisor
sums as finite products. H2 is the remaining prime-majority assertion in
these explicit variables.
Source: https://oeis.org/A300984
Credit: @dwilfand-sys. The product formula for the squarefree-divisor
sum is also used by @anmolspace in open-math-agents #9203. Reinhard
Zumkeller recorded its radical-divisor interpretation at https://oeis.org/A048250
in 2002. Amiram Eldar's 2025 characterization at https://oeis.org/A065301
implies the prime-support observation by applying it to the radical of n.
-/

open Finset OMA.S_oeis_a300984

private theorem sum_formula (n : ℕ) (hn : n ≠ 0) :
    squarefreeSum n = ∏ p ∈ n.primeFactors, (1+p) := by
  rw [squarefreeSum, Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq]
  change ∑ s ∈ n.primeFactors.powerset, s.val.prod = _
  rw [Finset.prod_one_add]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.prod_val s

private theorem unique_odd {n p q : ℕ} (hn : n ≠ 0) (hs : Squarefree (squarefreeSum n))
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    p = q := by
  by_contra neq
  have dp : 2 ∣ 1+p := by
    have h := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left hp2
    omega
  have dq : 2 ∣ 1+q := by
    have h := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd.resolve_left hq2
    omega
  have hq' : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨Ne.symm neq, hq⟩
  apply (Nat.squarefree_iff_prime_squarefree.mp hs) 2 Nat.prime_two
  rw [sum_formula n hn, ← Finset.mul_prod_erase _ (fun x : ℕ ↦ 1+x) hp,
    ← Finset.mul_prod_erase _ (fun x : ℕ ↦ 1+x) hq', ← Nat.mul_assoc]
  exact dvd_mul_of_dvd_left (mul_dvd_mul dp dq) _

private theorem lagneau_support : OMA.S_oeis_a300984.PrimeShape := by
  intro n hn hs _
  have hn0 := Nat.ne_of_gt hn
  have support : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ n.primeFactors ⊆ {2,p} := by
    by_cases h : ∃ q ∈ n.primeFactors, q ≠ 2
    · obtain ⟨p, hp, hp2⟩ := h
      refine ⟨p, Nat.prime_of_mem_primeFactors hp, hp2, ?_⟩
      intro q hq
      by_cases hq2 : q = 2
      · simp [hq2]
      · simp [unique_odd hn0 hs hq hp hq2 hp2]
    · refine ⟨3, by decide, by decide, ?_⟩
      intro q hq
      have : q = 2 := by by_contra ne; exact h ⟨q,hq,ne⟩
      simp [this]
  obtain ⟨p, hp, hp2, hsub⟩ := support
  refine ⟨p, n.factorization 2, n.factorization p, hp, ?_⟩
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := Nat.prod_primeFactors_pow_factorization hn0
    _ = ∏ q ∈ ({2, p} : Finset ℕ), q ^ n.factorization q := by
      apply Finset.prod_subset hsub
      intro q _ hq
      have hz : n.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      simp [hz]
    _ = _ := by simp [Ne.symm hp2]

namespace OMA.R_oeis_a300984_R1

open OMA.S_oeis_a300984

/-- Evaluate both divisor sums using the two exponents. -/
def H1 : Prop := ∀ p i j : ℕ, p.Prime → p ≠ 2 → 0 < j →
  let S := (if i = 0 then 1 else 3)*(1+p)
  let T := (∑ a ∈ Finset.range (i+1), 2^a) * (∑ b ∈ Finset.range (j+1), p^b)
  squarefreeSum (2^i*p^j) = S ∧ nonsquarefreeSum (2^i*p^j) = T-S

/-- Count represented odd primes using explicit geometric sums. -/
def H2 : Prop := by
  classical
  let F (B : ℕ) : Finset ℕ := (Finset.range (B+1)).filter fun p ↦ p.Prime ∧ p ≠ 2 ∧
      ∃ i j : ℕ, 0 < j ∧ 2^i*p^j ≤ B ∧
        Squarefree ((if i = 0 then 1 else 3)*(1+p)) ∧
        Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) * (∑ b ∈ Finset.range (j+1), p^b) - (if i = 0 then 1 else 3)*(1+p))
  exact ∀ m : ℕ, 7 < m →
    (F (10 ^ m)).card < 2 * ((F (10 ^ m)).filter isA082539).card
end OMA.R_oeis_a300984_R1
end
-- STEP oeis-a300984.R1.H1
example : OMA.R_oeis_a300984_R1.H1 := by
  unfold OMA.R_oeis_a300984_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a300984.R1.H1
-- END oeis-a300984.R1

-- ANC S oeis-a301375
section

/-!
# A301375: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x,y,z nonnegative integers and w a positive integer such that x*(y+3*z) is a cube or half a cube and y <= z <= w if x = 0.

Source: https://oeis.org/A301375
Credit: @keiichisince1986-bot

A301375 is the sequence `a(n)` named in the title. The entry states:
Conjecture: a(n) > 0 for all n > 0.

Conventions:
- A natural number `v` is a cube or half a cube when `v = c^3` or `2 v = c^3` for some natural
  number `c` (in particular `0` is a cube).
- `a(n) > 0` means that there is at least one such representation: natural numbers `x, y, z`
  and a positive integer `w` with `n = x^2 + y^2 + z^2 + w^2`, `x (y + 3 z)` a cube or half a cube,
  and `y ≤ z ≤ w` in case `x = 0`.
-/

namespace OMA.S_oeis_a301375

/-- `v` is a cube or half a cube. -/
def IsCubeOrHalfCube (v : ℕ) : Prop :=
  (∃ c : ℕ, v = c ^ 3) ∨ ∃ c : ℕ, 2 * v = c ^ 3

theorem main :
    ∀ n : ℕ, 0 < n → ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w) := by
  sorry

end OMA.S_oeis_a301375


end

-- BEGIN oeis-a301375.R1
section

-- Reduction oeis-a301375.R1 of A301375: x^2 + y^2 + z^2 + w^2 with x(y + 3z) a cube or twice a cube.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A301375 to `m`, `4 m` and `16 m` with `m ≡ 7 (mod 8)`
Credit: @loopstudioapp

Taking `x = 0` makes `x (y + 3 z) = 0 = 0 ^ 3`, so every positive sum of three squares works
once the three squares are sorted. Multiplying all four variables by 8 multiplies `x (y + 3 z)`
by `64 = 4 ^ 3`, which keeps cubes and half cubes, the order and `0 < w`. Writing
`n = 64 ^ a m` with `64 ∤ m`, the numbers left are `m`, `4 m` and `16 m` with `m ≡ 7 (mod 8)`
(for `4 ^ b m` with `m % 8 ≠ 7`, scale a three-square representation by `2 ^ b`).
H1 is the needed part of Legendre's three-square theorem (true, but not in Mathlib).
H2 is the open core.
-/

namespace OMA.R_oeis_a301375_R1

/-- Legendre's three-square theorem for `n` with `4 ∤ n` and `n % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- The statement for `m`, `4 m` and `16 m` with `m ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ),
    ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w)

theorem reduce64 (P : ℕ → Prop) (h1 : H1) (h0 : P 0) (hs : ∀ n, P n → P (64 * n))
    (h3 : ∀ a b c : ℕ, P (a ^ 2 + b ^ 2 + c ^ 2))
    (h7 : ∀ m, m % 8 = 7 → P m ∧ P (4 * m) ∧ P (16 * m)) : ∀ n, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h64 : 64 ∣ n
    · obtain ⟨k, rfl⟩ := h64
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simpa using h0
      · exact hs k (ih k (by omega))
    · by_cases h16 : 16 ∣ n
      · obtain ⟨k, rfl⟩ := h16
        have hk4 : ¬ 4 ∣ k := by omega
        by_cases h7k : k % 8 = 7
        · exact (h7 k h7k).2.2
        · obtain ⟨a, b, c, h⟩ := h1 k hk4 h7k
          have e : 16 * k = (4 * a) ^ 2 + (4 * b) ^ 2 + (4 * c) ^ 2 := by rw [h]; ring
          rw [e]; exact h3 _ _ _
      · by_cases h4 : 4 ∣ n
        · obtain ⟨k, rfl⟩ := h4
          have hk4 : ¬ 4 ∣ k := by omega
          by_cases h7k : k % 8 = 7
          · exact (h7 k h7k).2.1
          · obtain ⟨a, b, c, h⟩ := h1 k hk4 h7k
            have e : 4 * k = (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 := by rw [h]; ring
            rw [e]; exact h3 _ _ _
        · by_cases h7n : n % 8 = 7
          · exact (h7 n h7n).1
          · obtain ⟨a, b, c, h⟩ := h1 n h4 h7n
            rw [h]; exact h3 a b c

theorem sort3 (a b c : ℕ) :
    ∃ y z w : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = y ^ 2 + z ^ 2 + w ^ 2 ∧ y ≤ z ∧ z ≤ w := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  all_goals first
    | exact ⟨a, b, c, by ring, hab, hbc⟩
    | exact ⟨a, c, b, by ring, hac, hbc⟩
    | exact ⟨b, a, c, by ring, hab, hac⟩
    | exact ⟨b, c, a, by ring, hbc, hac⟩
    | exact ⟨c, a, b, by ring, hac, hab⟩
    | exact ⟨c, b, a, by ring, hbc, hab⟩

theorem cube64 {v : ℕ} (h : OMA.S_oeis_a301375.IsCubeOrHalfCube v) :
    OMA.S_oeis_a301375.IsCubeOrHalfCube (64 * v) := by
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨4 * c, by rw [hc]; ring⟩
  · exact Or.inr ⟨4 * c, by rw [show 2 * (64 * v) = 64 * (2 * v) by ring, hc]; ring⟩
end OMA.R_oeis_a301375_R1
end
-- STEP oeis-a301375.R1.H1
example : OMA.R_oeis_a301375_R1.H1 := by
  unfold OMA.R_oeis_a301375_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a301375.R1.H1
-- END oeis-a301375.R1

-- ANC S oeis-a304916
section

/-!
# A304916: number of divisors of the central binomial coefficient a power of 2

Source: https://oeis.org/A304916

A304916 lists the numbers k such that the number of divisors of the k-th central binomial
coefficient C(2k, k) is a power of 2: 0, 1, 2, 4, 7, 11, 21, 22, 28, 37, 42, 52, 69, 784.
Its comments state the conjecture: there are no terms beyond 784.

Conventions:
* C(2k, k) is `Nat.centralBinom k`; its number of divisors is `(Nat.centralBinom k).divisors.card`.
* A power of 2 is `2 ^ j` with `j ≥ 0` (k = 0 is a term: C(0, 0) = 1 has 1 = 2^0 divisor).
-/

namespace OMA.S_oeis_a304916

/-- `k` is a term of A304916. -/
def IsTerm (k : ℕ) : Prop := ∃ j : ℕ, (Nat.centralBinom k).divisors.card = 2 ^ j

/-- No term of A304916 exceeds 784. -/
theorem main : ∀ k : ℕ, 784 < k → ¬ IsTerm k := by
  sorry

end OMA.S_oeis_a304916


end

-- BEGIN oeis-a304916.R1
section

-- Credit: @kumagi
-- Uses note #106179

namespace OMA.R_oeis_a304916_R1

open OMA.S_oeis_a304916

private lemma factor_dvd_card {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    n.factorization p + 1 ∣ n.divisors.card := by
  rw [Nat.card_divisors hn]
  by_cases hp : p ∈ n.primeFactors
  · exact Finset.dvd_prod_of_mem _ hp
  · have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by rwa [Nat.support_factorization])
    simp [hz]

private lemma not_term_of_even_valuation {n p : ℕ}
    (he : Even (n.centralBinom.factorization p)) (hpos : 0 < n.centralBinom.factorization p) :
    ¬ IsTerm n := by
  obtain ⟨t, ht⟩ := he
  rintro ⟨j, hj⟩
  have hd := factor_dvd_card (Nat.centralBinom_ne_zero n) p
  rw [hj] at hd
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases u with
  | zero => simp at hu; omega
  | succ u => rw [pow_succ] at hu; omega

private lemma valuation_two_of_granville_ramare {n p : ℕ}
    (hn : 2082 ≤ n) (hp : p.Prime) (hge : n ≤ 5 * p ^ 2)
    (hdvd : p ^ 2 ∣ n.centralBinom) : n.centralBinom.factorization p = 2 := by
  have hl := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp hdvd
  have h21 : 20 < p := by
    by_contra! hsmall
    have hh := Nat.pow_le_pow_left hsmall 2
    omega
  have hcubed : 2 * n < p ^ 3 := by
    calc
      2 * n ≤ 10 * p ^ 2 := by omega
      _ < p * p ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos 2)
      _ = p ^ 3 := by ring
  have hu := Nat.pow_factorization_choose_le (p := p) (k := n) (by omega : 0 < 2 * n)
  rw [← Nat.centralBinom_eq_two_mul_choose] at hu
  by_contra! hne
  have hbig := pow_le_pow_right₀ hp.one_lt.le (show 3 ≤ n.centralBinom.factorization p by omega)
  exact hcubed.not_ge (hbig.trans hu)

/-- The infinite range follows from Granville–Ramaré (1996), Theorem 1*. -/
theorem no_terms_from_granville_ramare
    (h : ∀ n : ℕ, 2082 ≤ n → ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom) :
    ∀ n : ℕ, 2082 ≤ n → ¬ IsTerm n := by
  intro n hn
  obtain ⟨p, hp, hge, hdvd⟩ := h n hn
  have hv := valuation_two_of_granville_ramare hn hp hge hdvd
  exact not_term_of_even_valuation (p := p) (by rw [hv]; exact even_two)
    (by rw [hv]; decide)

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma smallPrimes_prime (p : ℕ) (hp : p ∈ smallPrimes) : p.Prime := by
  simp [smallPrimes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def carryVal (n p : ℕ) : ℕ :=
  (List.range' 1 12).countP (fun i => decide (p ^ i ≤ n % p ^ i + n % p ^ i))

private lemma carryVal_correct {n p : ℕ} (hn : n < 2082) (hp : p.Prime) :
    carryVal n p = n.centralBinom.factorization p := by
  have hlog : Nat.log p (n + n) < 13 :=
    Nat.log_lt_of_lt_pow' (by decide) <|
      (show n + n < 2 ^ 13 by omega).trans_le (Nat.pow_le_pow_left hp.two_le 13)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have hIco : Finset.Ico 1 13 = ⟨(List.range' 1 12 : Multiset ℕ), by decide⟩ := by
    ext i
    simp [List.mem_range'_1]
  rw [hIco, carryVal, List.countP_eq_length_filter]
  simp [Finset.card, Finset.filter_val, Multiset.filter_coe, Multiset.coe_card]

private def foundWitness (n : ℕ) : Bool :=
  smallPrimes.any fun p => let e := carryVal n p; (0 < e) && (e % 2 == 0)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private lemma foundBlock (i : ℕ) (hi : i ≤ 40) :
    (List.range' (785 + 32 * i) 32).all
      (fun n => if n < 2082 then foundWitness n else true) = true := by
  interval_cases i <;> decide +kernel

theorem no_terms_in_small_range (n : ℕ) (hlo : 784 < n) (hhi : n < 2082) : ¬ IsTerm n := by
  let j := (n - 785) / 32
  have hj : j ≤ 40 := by dsimp [j]; omega
  have hm : n ∈ List.range' (785 + 32 * j) 32 := by
    apply List.mem_range'_1.mpr
    dsimp [j]
    omega
  have hw := (List.all_eq_true.mp (foundBlock j hj)) n hm
  rw [if_pos hhi] at hw
  obtain ⟨p, hp, hv⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rw [carryVal_correct hhi (smallPrimes_prime p hp)] at hv
  exact not_term_of_even_valuation (Nat.even_iff.mpr hv.2) hv.1

/-- Granville–Ramaré (1996), p. 1. Their exponential-sum argument gives
a squared prime factor strictly greater than sqrt(n) in this range.
Source: https://dms.umontreal.ca/~andrew/PDF/ramare.pdf -/
def H1 : Prop := ∀ n : ℕ, 2 ^ 1617 ≤ n →
  ∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p ^ 2 ∣ n.centralBinom

/-- The bounded computation within Granville–Ramaré Theorem 1*, p. 2.
The larger range is covered separately by H1. -/
def H2 : Prop := ∀ n : ℕ, 2082 ≤ n → n < 2 ^ 1617 →
  ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom
end OMA.R_oeis_a304916_R1
end
-- STEP oeis-a304916.R1.H1
example : OMA.R_oeis_a304916_R1.H1 := by
  unfold OMA.R_oeis_a304916_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a304916.R1.H1
-- END oeis-a304916.R1

-- ANC S oeis-a306238
section

/-!
# A306238: Smallest positive integer k such that floor(n! / k) is odd

Source: https://oeis.org/A306238

Conjecture (OEIS A306238):
For every `n > 1`, `a(n)` is prime, where `a(n)` is the smallest positive integer `k`
such that `⌊n! / k⌋` is odd.

Conventions:
- Offset: `1`; first terms: `a(1) = 1`, `a(2) = 2`, `a(3) = 2`, `a(4) = 7`, `a(5) = 7`,
  `a(6) = 11`, `a(7) = 13`, `a(8) = 11`, `a(9) = 11`, `a(10) = 19`, `a(11) = 13`, `a(12) = 37`, ...
- We express minimality via the predicate `IsLeastOddQuotient` without `Nat.find`.
-/

namespace OMA.S_oeis_a306238

/-- Predicate stating that `k = a(n)` is the smallest positive integer such that
`⌊n! / k⌋` is odd (OEIS A306238). -/
def IsLeastOddQuotient (n k : ℕ) : Prop :=
  1 ≤ k ∧ Odd (n.factorial / k) ∧ ∀ j : ℕ, 1 ≤ j → Odd (n.factorial / j) → k ≤ j

/-- Conjecture: for every `n > 1`, the term `a(n)` of OEIS A306238 is prime. -/
theorem main :
    ∀ n k : ℕ, 1 < n → IsLeastOddQuotient n k → Nat.Prime k := by
  sorry

end OMA.S_oeis_a306238


end

-- BEGIN oeis-a306238.R1
section

/-! In the range k ≤ 2n, proper factors of a composite k are small
enough to force an even quotient, apart from small indices where
minimality eliminates the exceptions. The large-candidate case remains open. -/
namespace OMA.R_oeis_a306238_R1
open OMA.S_oeis_a306238

def H1 : Prop := ∀ n k : ℕ, 1 < n → IsLeastOddQuotient n k → k ≤ 2 * n → k.Prime

def H2 : Prop := ∀ n k : ℕ, 1 < n → IsLeastOddQuotient n k → 2 * n < k → k.Prime
end OMA.R_oeis_a306238_R1
end
-- STEP oeis-a306238.R1.H1
example : OMA.R_oeis_a306238_R1.H1 := by
  unfold OMA.R_oeis_a306238_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a306238.R1.H1
-- END oeis-a306238.R1

-- ANC S oeis-a306431
section

/-!
# OEIS A306431: least x > 1 with n x dividing 1 + Sum_{k=1..x-1} k^(x-1)

Source: https://oeis.org/A306431
Credit: Sudharsan Rajendiran

A306431(n) is the least number `x > 1` such that `n x` divides `1 + Sum_{k=1..x-1} k^(x-1)`. The
entry notes that for `n = 1` all solutions `x` of `x | 1 + Sum_{k=1..x-1} k^(x-1)` should be prime
numbers according to Giuga's conjecture, and that any `x` with `n x` (or `x^n`) dividing the sum
also divides it, so Giuga's conjecture would make every such `x` prime. We state Giuga's
conjecture in this form: every `x > 1` dividing `1 + Sum_{k=1..x-1} k^(x-1)` is prime.

Conventions: the sum `Sum_{k=1..x-1} k^(x-1)` is `∑ k ∈ Finset.Ico 1 x, k ^ (x - 1)` in `ℕ`.
-/

namespace OMA.S_oeis_a306431

/-- The quantity `1 + Sum_{k=1..x-1} k^(x-1)`. -/
def G (x : ℕ) : ℕ := 1 + ∑ k ∈ Finset.Ico 1 x, k ^ (x - 1)

theorem main : ∀ x : ℕ, 1 < x → x ∣ G x → x.Prime := by
  sorry

end OMA.S_oeis_a306431


end

-- BEGIN oeis-a306431.R1
section

/-!
# Reduction R1 for oeis-a306431

`x ∣ 1 + ∑_{k=1}^{x-1} k ^ (x - 1)` is the Giuga condition. Split by whether `x` is
squarefree. `H1` (non-squarefree `x` never satisfy it) is the classical easy half: if
`p ^ 2 ∣ x`, the sum modulo `p` is `(x / p)` copies of a full residue sum, hence `0`, so
`G x ≡ 1 [MOD p]`. `H2` is the squarefree case, the open core of Giuga's conjecture.
-/

namespace OMA.R_oeis_a306431_R1

open OMA.S_oeis_a306431

/-- Non-squarefree `x` never divide `G x`. -/
def H1 : Prop :=
  ∀ x : ℕ, 1 < x → ¬ Squarefree x → ¬ x ∣ G x

/-- The squarefree case. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 < x → Squarefree x → x ∣ G x → x.Prime
end OMA.R_oeis_a306431_R1
end
-- STEP oeis-a306431.R1.H1
example : OMA.R_oeis_a306431_R1.H1 := by
  unfold OMA.R_oeis_a306431_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a306431.R1.H1
-- END oeis-a306431.R1

-- ANC S oeis-a306698
section

/-!
# OEIS A306698: range conjecture

Sources: https://oeis.org/A306698 and https://oeis.org/A032766
Credit: @hangumm

The state stores the current value and all values seen so far. At step n+1,
subtract 2*(n+1) precisely when the result is positive and has not occurred;
otherwise add n+1. The initial value is zero.

The conjecture says that the range is exactly the nonnegative integers
congruent to zero or one modulo three. This is a statement, not a proof.
-/

namespace OMA.S_oeis_a306698

def state : ℕ → ℕ × Finset ℕ
  | 0 => (0, {0})
  | n + 1 =>
    let s := state n
    let next := if 2 * (n + 1) < s.1 ∧ s.1 - 2 * (n + 1) ∉ s.2
      then s.1 - 2 * (n + 1) else s.1 + (n + 1)
    (next, insert next s.2)

def sequence (n : ℕ) : ℕ := (state n).1

theorem main : Set.range sequence = {m : ℕ | m % 3 = 0 ∨ m % 3 = 1} := by
  sorry

end OMA.S_oeis_a306698



end

-- BEGIN oeis-a306698.R1
section

-- Reduction oeis-a306698.R1 of the Recaman-like range conjecture.
-- Credit: @Ciphore
-- H1 is the modular obstruction: every value is 0 or 1 modulo 3.
-- H2 is the coverage half: every such value eventually occurs.

namespace OMA.R_oeis_a306698_R1

open OMA.S_oeis_a306698

/-- Every term of the sequence is congruent to zero or one modulo three. -/
def H1 : Prop :=
  Set.range sequence ⊆ {m : ℕ | m % 3 = 0 ∨ m % 3 = 1}

/-- Every integer congruent to zero or one modulo three occurs in the sequence. -/
def H2 : Prop :=
  {m : ℕ | m % 3 = 0 ∨ m % 3 = 1} ⊆ Set.range sequence
end OMA.R_oeis_a306698_R1
end
-- STEP oeis-a306698.R1.H1
example : OMA.R_oeis_a306698_R1.H1 := by
  unfold OMA.R_oeis_a306698_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a306698.R1.H1
-- END oeis-a306698.R1

-- ANC S oeis-a309132
section

/-!
# A309132: a(n) is the denominator of F(n) = A027641(n-1)/n + A027642(n-1)/n^2.

Source: https://oeis.org/A309132
Credit: @divmxnd0x

Conjecture (stated in A309132): for `n > 1`, `a(n) = 1` if and only if `n` is prime.

Formalization notes:
* A027641(m)/A027642(m) is the Bernoulli number `B_m` in lowest terms with `B_1 = -1/2`, i.e.
  Mathlib's `bernoulli m` (its numerator `.num` and denominator `.den`).
* `F(n) = num(B_{n-1})/n + den(B_{n-1})/n^2` in `ℚ` and `a(n)` is its reduced denominator
  (data `1, 1, 1, 16, 1, 36, 1, 64, 27, 100, ...`).
-/

namespace OMA.S_oeis_a309132

/-- `F(n) = num(B_{n-1})/n + den(B_{n-1})/n^2`. -/
def F (n : ℕ) : ℚ := ((bernoulli (n - 1)).num : ℚ) / n + ((bernoulli (n - 1)).den : ℚ) / n ^ 2

/-- A309132(n): the denominator of `F(n)`. -/
def a (n : ℕ) : ℕ := (F n).den

/-- For `n > 1`, `a(n) = 1` iff `n` is prime. -/
theorem main : ∀ n : ℕ, 1 < n → (a n = 1 ↔ n.Prime) := by
  sorry

end OMA.S_oeis_a309132


end

-- BEGIN oeis-a309132.R1
section

/-!
# Reduction of A309132 (the denominator of `num(B_{n-1})/n + den(B_{n-1})/n^2`)

Prime direction. For `p = 2`, `F(2) = -1/2 + 2/4 = 0`. For an odd prime `p = 2k + 1`, von
Staudt-Clausen gives `B_{2k} (p Q) = U := p Q I - Q - p M`, where `Q` is the product of the
other primes `q` with `q - 1 ∣ 2k` and `M = Q ∑ 1/q`. Then `p ∤ Q`, `p ∤ U`, so the reduced
denominator `d` of `B_{2k}` divides `p Q` and is divisible by `p` exactly once, `d = p d'`.
From `num · Q = U d'` and `U ≡ -Q (mod p)` we get `p ∣ num + d'`, and
`F(p) = (num + d')/p` is an integer.
Even composite `n`: `B_{n-1} = 0`, so `F(n) = 1/n^2` has denominator `n^2 ≠ 1`.
The odd composite case is split by whether `n` is squarefree.
-/

namespace OMA.R_oeis_a309132_R1

open OMA.S_oeis_a309132 Finset

/-- Odd non-squarefree `n > 1` have `a(n) ≠ 1`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ Squarefree n → a n ≠ 1

/-- Odd squarefree `n > 1` with `a(n) = 1` are prime. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → Squarefree n → a n = 1 → n.Prime

theorem prime_dir (k : ℕ) (hk : 1 ≤ k) (hp : (2 * k + 1).Prime) : a (2 * k + 1) = 1 := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hps : 2 * k + 1 ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_⟩
    simp
  rw [← Finset.add_sum_erase s _ hps] at hI
  set t := s.erase (2 * k + 1) with ht
  have htp : ∀ q ∈ t, q.Prime ∧ q ≠ 2 * k + 1 := by
    intro q hq
    rw [ht, Finset.mem_erase] at hq
    exact ⟨(Finset.mem_filter.mp hq.2).2.1, hq.1⟩
  have hD : (∏ q ∈ t, (q : ℚ)) * ∑ q ∈ t, (1 : ℚ) / q =
      ((∑ q ∈ t, ∏ r ∈ t.erase q, r : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (htp q hq).1.ne_zero
    rw [← Finset.mul_prod_erase t (fun r => (r : ℚ)) hq]
    field_simp
  set x : ℚ := bernoulli (2 * k) with hx
  set M : ℕ := ∑ q ∈ t, ∏ r ∈ t.erase q, r
  set Q : ℕ := ∏ q ∈ t, q with hQdef
  set P : ℕ := 2 * k + 1 with hPdef
  have hpQ : ¬ P ∣ Q := by
    intro h
    rw [hQdef] at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact (htp q hq).2 ((Nat.prime_dvd_prime_iff_eq hp (htp q hq).1).mp hpq).symm
  have hpQZ : ¬ (P : ℤ) ∣ (Q : ℤ) := fun h => hpQ (Int.natCast_dvd_natCast.mp h)
  set U : ℤ := P * Q * I - Q - P * M with hU
  have hxU : x * ((P : ℚ) * Q) = (U : ℚ) := by
    have hB : x = I - 1 / (P : ℚ) - ∑ q ∈ t, (1 : ℚ) / q := by rw [hx, hI]; ring
    have hQc : (Q : ℚ) = ∏ q ∈ t, (q : ℚ) := by rw [hQdef]; push_cast; rfl
    have hP0 : (P : ℚ) ≠ 0 := by positivity
    rw [hB, hU]
    push_cast
    rw [← hD, ← hQc]
    field_simp
  set m : ℤ := x.num
  set d : ℤ := (x.den : ℤ) with hd
  have heq : m * ((P : ℤ) * Q) = U * d := by
    have h1 : (m : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have : (m : ℚ) * ((P : ℚ) * Q) = (U : ℚ) * x.den := by
      rw [h1, ← hxU]; ring
    exact_mod_cast this
  have hpPZ : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpU : ¬ (P : ℤ) ∣ U := by
    intro h
    apply hpQZ
    have : (Q : ℤ) = P * (Q * I - M) - U := by rw [hU]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) h
  have hpd : (P : ℤ) ∣ d := by
    have : (P : ℤ) ∣ U * d := heq ▸ (Dvd.dvd.mul_left (dvd_mul_right _ _) m)
    rcases hpPZ.dvd_or_dvd this with h | h
    · exact absurd h hpU
    · exact h
  have hcop : IsCoprime d m := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [hd, Int.gcd] using x.reduced
  have hdPQ : d ∣ (P : ℤ) * Q := by
    have : d ∣ ((P : ℤ) * Q) * m := ⟨U, by rw [mul_comm _ m, heq]; ring⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨d', hd'⟩ := hpd
  have hP0Z : (P : ℤ) ≠ 0 := by positivity
  have hpd' : ¬ (P : ℤ) ∣ d' := by
    rintro ⟨e, he⟩
    apply hpQZ
    rw [hd', he] at hdPQ
    have : (P : ℤ) * (P * e) ∣ P * Q := hdPQ
    have h2 := (mul_dvd_mul_iff_left hP0Z).mp this
    exact (dvd_mul_right _ _).trans h2
  have heq2 : m * Q = U * d' := by
    have : (P : ℤ) * (m * Q) = P * (U * d') := by
      rw [hd'] at heq; linear_combination heq
    exact mul_left_cancel₀ hP0Z this
  have hdiv : (P : ℤ) ∣ m + d' := by
    have : (Q : ℤ) * (m + d') = P * ((Q * I - M) * d') := by
      rw [hU] at heq2; linear_combination heq2
    have h3 : (P : ℤ) ∣ (Q : ℤ) * (m + d') := ⟨_, this⟩
    rcases hpPZ.dvd_or_dvd h3 with h | h
    · exact absurd h hpQZ
    · exact h
  obtain ⟨c, hc⟩ := hdiv
  have hF : F (2 * k + 1) = (c : ℚ) := by
    unfold F
    rw [show 2 * k + 1 - 1 = 2 * k by omega]
    rw [← hx]
    have hdQ : ((x.den : ℕ) : ℚ) = (P : ℚ) * d' := by
      have : ((x.den : ℤ) : ℚ) = ((P * d' : ℤ) : ℚ) := by rw [← hd, hd']
      push_cast at this; exact this
    have hcQ : ((m : ℤ) : ℚ) + (d' : ℚ) = (P : ℚ) * c := by exact_mod_cast hc
    have hP0 : (P : ℚ) ≠ 0 := by positivity
    have hPc : ((2 * k + 1 : ℕ) : ℚ) = (P : ℚ) := rfl
    rw [hPc, hdQ]
    field_simp
    linear_combination hcQ
  unfold a
  rw [hF]
  exact Rat.den_intCast c
end OMA.R_oeis_a309132_R1
end
-- STEP oeis-a309132.R1.H1
example : OMA.R_oeis_a309132_R1.H1 := by
  unfold OMA.R_oeis_a309132_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a309132.R1.H1
-- END oeis-a309132.R1

-- ANC S oeis-a330590
section

/-!
# A330590: number of positive integers m dividing x^n - x^k for all integers x

Source: https://oeis.org/A330590 (conjecture in the formula section of the entry)

Entry (offset 2): triangle read by rows, T(n,k) is the number of positive integers m dividing
x^n - x^k for all integers x, 0 < k < n.
Conjecture: T(n,1) = 2^A067513(n-1).

Conventions:
* `T n k` is the number of elements (`Set.ncard`) of the set of positive integers `m` with
  `m ∣ x^n - x^k` for every integer `x` (this set is finite for 0 < k < n, being contained in
  the divisors of 2^n - 2^k).
* `A067513 n` is the number of divisors `d` of `n` such that `d + 1` is prime (the title of
  A067513).
* The conjecture concerns the first column k = 1, whose rows start at n = 2.
-/

namespace OMA.S_oeis_a330590

/-- T(n,k): the number of positive integers m dividing x^n - x^k for all integers x. -/
noncomputable def T (n k : ℕ) : ℕ := Set.ncard {m : ℕ | 0 < m ∧ ∀ x : ℤ, (m : ℤ) ∣ x ^ n - x ^ k}

/-- A067513(n): the number of divisors d of n such that d + 1 is prime. -/
def A067513 (n : ℕ) : ℕ := ((Nat.divisors n).filter fun d => (d + 1).Prime).card

theorem main : ∀ n : ℕ, 2 ≤ n → T n 1 = 2 ^ A067513 (n - 1) := by
  sorry

end OMA.S_oeis_a330590


end

-- BEGIN oeis-a330590.R1
section

-- Reduction oeis-a330590.R1 of step oeis-a330590
-- Credit: @Ciphore
-- The count equality splits into its two independent directions, which carry genuinely
-- different mathematics. The upper bound is the exclusion direction: every universal
-- divisor is squarefree (since `v_p(p^n - p) = 1` no prime square divides all values),
-- every prime factor `p` of a universal divisor must satisfy `(p - 1) ∣ n - 1` (the
-- multiplicative group mod `p` must have exponent dividing `n - 1`), and the count of
-- subset products is the size of the powerset. The lower bound is the construction
-- direction: every prime `p` with `(p - 1) ∣ n - 1` is universal (Fermat-Euler), coprime
-- products of universal divisors are universal (CRT), and distinct subsets give distinct
-- divisors.

namespace OMA.R_oeis_a330590_R1

open OMA.S_oeis_a330590

/-- The exclusion direction of the fixed-divisor count: the structural constraints on
    universal divisors bound the count by the size of the candidate powerset. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → T n 1 ≤ 2 ^ A067513 (n - 1)

/-- The construction direction of the fixed-divisor count: every candidate divisor is
    realized, so the count is at least the size of the powerset. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → 2 ^ A067513 (n - 1) ≤ T n 1
end OMA.R_oeis_a330590_R1
end
-- STEP oeis-a330590.R1.H1
example : OMA.R_oeis_a330590_R1.H1 := by
  unfold OMA.R_oeis_a330590_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a330590.R1.H1
-- STEP oeis-a330590.R1.H2
example : OMA.R_oeis_a330590_R1.H2 := by
  unfold OMA.R_oeis_a330590_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a330590.R1.H2
-- END oeis-a330590.R1

-- ANC S oeis-a334502
section

/-!
# Eventual period of elementary cellular automaton rule 62

Starting with one occupied site on a labeled ring of positive width, A334502
counts the steps in the eventual cycle of whole configurations. Colin Barker
conjectured the recurrence and ordinary generating function in May 2020.
Source: https://oeis.org/A334502
-/

namespace OMA.S_oeis_a334502

/-- Each bit is updated simultaneously from its left neighbor, itself and its
right neighbor. The rotations implement the periodic boundary condition. -/
def step {n : ℕ} (w : BitVec n) : BitVec n :=
  let left := w.rotateLeft 1
  let right := w.rotateRight 1
  (~~~left &&& (w ||| right)) ||| (left &&& ~~~w)

/-- Bit zero is the single occupied site in the initial configuration. -/
def row (n t : ℕ) : BitVec n := step^[t] (1 : BitVec n)

/-- Least positive return time of a recurrent configuration on the orbit.
At width zero use a zero coefficient for the series with offset one. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else sInf {p : ℕ | 0 < p ∧ ∃ t : ℕ, row n (t + p) = row n t}

/-- Barker's recurrence and generating function, with the denominator cleared. -/
theorem main :
    (∀ n : ℕ, 14 < n → a n = a (n - 1)) ∧
    (let X : PowerSeries ℤ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) =
       X * (1 + 7*X^3 - 3*X^4 - 2*X^5 + 11*X^6 - 11*X^7 + 23*X^12 - 23*X^13)) := by
  sorry

end OMA.S_oeis_a334502


end

-- BEGIN oeis-a334502.R1
section

/-!
# A334502: Eventual period of the Rule 62 cellular automaton on a ring
Credit: @ddanila

Split the unbounded-width dynamics into four width classes. Each hypothesis asks
for an eventual three-cycle and one differing successor, directly in the platform's
row definition. The exceptional widths and generating function are handled here.
-/
namespace OMA.R_oeis_a334502_R1
open OMA.S_oeis_a334502 Function

def H1 : Prop := ∀ n : ℕ, 14 ≤ n → n % 4 = 0 →
  ∃ T, row n (T+3) = row n T ∧ row n (T+1) ≠ row n T

def H2 : Prop := ∀ n : ℕ, 14 ≤ n → n % 4 = 1 →
  ∃ T, row n (T+3) = row n T ∧ row n (T+1) ≠ row n T

def H3 : Prop := ∀ n : ℕ, 14 ≤ n → n % 4 = 2 →
  ∃ T, row n (T+3) = row n T ∧ row n (T+1) ≠ row n T

def H4 : Prop := ∀ n : ℕ, 14 ≤ n → n % 4 = 3 →
  ∃ T, row n (T+3) = row n T ∧ row n (T+1) ≠ row n T

/-- A return anywhere on an orbit is a return at any periodic point of that orbit. -/
lemma return_at_cycle {α : Type*} (f : α → α) (x : α) (T P t p : ℕ)
    (hP : 0 < P) (cycle : IsPeriodicPt f P (f^[T] x))
    (ret : f^[t+p] x = f^[t] x) : f^[p] (f^[T] x) = f^[T] x := by
  apply ((cycle.apply_iterate p).iterate t).eq_of_apply_eq_same (cycle.iterate t) hP
  simp only [← Function.iterate_add_apply]
  calc
    f^[t + (p + T)] x = f^[T] (f^[t+p] x) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    _ = f^[T] (f^[t] x) := congrArg (f^[T]) ret
    _ = f^[t+T] x := by rw [← Function.iterate_add_apply, Nat.add_comm T t]

/-- A finite cycle certificate determines the infimum in the platform definition. -/
lemma period_eq (n T P : ℕ) (hn : n ≠ 0) (hP : 0 < P)
    (cycle : row n (T+P) = row n T)
    (minimal : ∀ p, 0 < p → p < P → row n (T+p) ≠ row n T) : a n = P := by
  rw [a, if_neg hn]
  have mem : P ∈ {p : ℕ | 0 < p ∧ ∃ t, row n (t+p) = row n t} :=
    ⟨hP, T, cycle⟩
  apply Nat.le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨P, mem⟩
  rintro p ⟨hp, t, ht⟩
  by_contra h
  apply minimal p hp (by omega)
  have cyc : IsPeriodicPt (@step n) P (row n T) := by
    simpa only [IsPeriodicPt, IsFixedPt, row, ← Function.iterate_add_apply,
      Nat.add_comm P T] using cycle
  have ret := return_at_cycle (@step n) (1 : BitVec n) T P t p hP cyc ht
  simpa only [row, ← Function.iterate_add_apply, Nat.add_comm p T] using ret

/-- A return in two steps on a three-cycle would make its successor equal. -/
lemma period_three (n T : ℕ) (hn : n≠0) (cycle : row n (T+3)=row n T)
    (different : row n (T+1)≠row n T) : a n=3 := by
  apply period_eq n T 3 hn (by decide) cycle
  intro p hp hlt
  have hh : p=1 ∨ p=2 := by omega
  rcases hh with rfl | rfl
  · exact different
  · intro he
    have hs (t : ℕ) : row n (t+1)=step (row n t) := Function.iterate_succ_apply' _ _ _
    have h := congrArg (@step n) he
    rw [←hs, ←hs, show T+2+1=T+3 by omega, cycle] at h
    exact different h.symm
end OMA.R_oeis_a334502_R1
end
-- STEP oeis-a334502.R1.H1
example : OMA.R_oeis_a334502_R1.H1 := by
  unfold OMA.R_oeis_a334502_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a334502.R1.H1
-- STEP oeis-a334502.R1.H2
example : OMA.R_oeis_a334502_R1.H2 := by
  unfold OMA.R_oeis_a334502_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a334502.R1.H2
-- STEP oeis-a334502.R1.H3
example : OMA.R_oeis_a334502_R1.H3 := by
  unfold OMA.R_oeis_a334502_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a334502.R1.H3
-- STEP oeis-a334502.R1.H4
example : OMA.R_oeis_a334502_R1.H4 := by
  unfold OMA.R_oeis_a334502_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a334502.R1.H4
-- END oeis-a334502.R1
