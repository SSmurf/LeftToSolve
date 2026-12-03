import Mathlib
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Image
set_option maxHeartbeats 40000

-- ANC S oeis-a274334
section

/-!
# OEIS A274334: numbers whose cube is the sum of 4 positive cubes

Source: https://oeis.org/A274334 (OEIS Foundation, CC BY-SA 4.0)
Credit: @sntntHb

The sequence lists, in increasing order and with offset 1, the numbers whose cube is the sum
of 4 positive cubes: 7, 12, 13, 14, 18, 20, 21, ... The entry records the comment:

  Conjecture: a(n) = n + 21 for all n > 50. - Charles R Greathouse IV, Jan 14 2017

We formalize this conjecture. The cubes need not be distinct. With offset 1, `a(n)` is the
`(n-1)`-th (zero-indexed) natural number with the property, i.e. `Nat.nth IsTerm (n - 1)`.
-/

namespace OMA.S_oeis_a274334

/-- `k` is a term: `k^3` is the sum of four positive cubes. -/
def IsTerm (k : ℕ) : Prop :=
  ∃ w x y z : ℕ, 0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ k ^ 3 = w ^ 3 + x ^ 3 + y ^ 3 + z ^ 3

/-- The `n`-th term (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- Greathouse's conjecture: `a(n) = n + 21` for every `n > 50`. -/
theorem main : ∀ n : ℕ, 50 < n → a n = n + 21 := by
  sorry

end OMA.S_oeis_a274334


end

-- BEGIN oeis-a274334.R1
section

-- Reduction oeis-a274334.R1 of A274334: Numbers whose cube is the sum of 4 positive cubes.
-- Credit: @avk-lab
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The conjecture says that every k ≥ 72 is a term and that exactly 50 numbers below 72 are terms.
A positive multiple of a term is a term. A composite k ≥ 72 is p * b with p its least prime
factor and p ≤ b < k: either b ≥ 72 (induction), or one of p, b is a term below 72, or both lie
in the exceptional set and k is one of finitely many products. So the conjecture reduces to
the primes p ≥ 73 (H1, the open part) and two finite checks (H2 by witnesses, H3 by search).
No polynomial identity can give H1: a linear family (m t + r)^3 = Σ (a_i t + b_i)^3 with
a_i ≥ 0 forces b_i = a_i r / m, so it only produces multiples of one solution.
-/

namespace OMA.R_oeis_a274334_R1

open OMA.S_oeis_a274334

/-- The open part: the cube of every prime p ≥ 73 is a sum of four positive cubes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 73 ≤ p → IsTerm p

/-- Finite, by explicit witnesses: the 50 terms below 72, and the products ≥ 72 of two
exceptional numbers (all of them are at most 71 * 71). -/
def H2 : Prop :=
  (∀ k : ℕ, k < 72 → k ∉ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ) → IsTerm k) ∧
  (∀ a ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ), ∀ b ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ), 72 ≤ a * b → IsTerm (a * b))

/-- Finite, by bounded search: the 22 exceptional numbers are not terms. -/
def H3 : Prop := ∀ k ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ), ¬ IsTerm k

theorem isTerm_mul {d : ℕ} (h : IsTerm d) {m : ℕ} (hm : 0 < m) : IsTerm (d * m) := by
  obtain ⟨w, x, y, z, hw, hx, hy, hz, e⟩ := h
  exact ⟨w * m, x * m, y * m, z * m, Nat.mul_pos hw hm, Nat.mul_pos hx hm, Nat.mul_pos hy hm,
    Nat.mul_pos hz hm, by rw [mul_pow, e]; ring⟩

theorem exists_factor {k : ℕ} (hk : 2 ≤ k) (hp : ¬ k.Prime) :
    ∃ p b : ℕ, p.Prime ∧ k = p * b ∧ p ≤ b ∧ b < k :=
  ⟨k.minFac, k / k.minFac, Nat.minFac_prime (by omega),
    (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm, Nat.minFac_le_div (by omega) hp,
    Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt⟩

theorem all_terms (h1 : H1) (h2 : H2) : ∀ k : ℕ, 72 ≤ k → IsTerm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hp : k.Prime
    · refine h1 k hp ?_
      rcases hk.eq_or_lt with rfl | h
      · exact absurd hp (by norm_num)
      · exact h
    · obtain ⟨p, b, hpp, rfl, hpb, hbk⟩ := exists_factor (by omega) hp
      have hp2 := hpp.two_le
      by_cases hb72 : 72 ≤ b
      · rw [mul_comm]; exact isTerm_mul (ih b hbk hb72) hpp.pos
      · by_cases hbE : b ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ)
        · by_cases hpE : p ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71} : Finset ℕ)
          · exact h2.2 p hpE b hbE hk
          · exact isTerm_mul (h2.1 p (by omega) hpE) (by omega)
        · rw [mul_comm]; exact isTerm_mul (h2.1 b (by omega) hbE) hpp.pos
end OMA.R_oeis_a274334_R1
end
-- STEP oeis-a274334.R1.H2
example : OMA.R_oeis_a274334_R1.H2 := by
  unfold OMA.R_oeis_a274334_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a274334.R1.H2
-- STEP oeis-a274334.R1.H3
example : OMA.R_oeis_a274334_R1.H3 := by
  unfold OMA.R_oeis_a274334_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a274334.R1.H3
-- END oeis-a274334.R1

-- ANC S oeis-a279040
section

/-!
# A279040: Even numbers 2k such that the smallest prime p satisfying p+q=2k (q prime) is greater than or equal to sqrt(k).

Source: https://oeis.org/A279040
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A279040 (Corinna Regina Böger, Dec 04 2016): It is
conjectured that a(230) = 503222 is the last term.

Conventions:
* The sequence has offset 1 (data 4, 6, 8, 10, 12, 14, 16, 18, 24, 28, 30, 36, ...).
* m = 2k is a term when the smallest prime p such that 2k - p is prime exists (`IsLeast`) and p >=
  sqrt(k), written k <= p^2 (predicate `T`).
* `503222 is the last term` says that 503222 is a term and every term is at most 503222.
-/

namespace OMA.S_oeis_a279040

/-- m is a term of A279040. -/
def T (m : ℕ) : Prop :=
  ∃ k p : ℕ, m = 2 * k ∧ IsLeast {p : ℕ | p.Prime ∧ (2 * k - p).Prime} p ∧ k ≤ p ^ 2

/-- The conjecture recorded in A279040. -/
theorem main : T 503222 ∧ ∀ m : ℕ, T m → m ≤ 503222 := by
  sorry

end OMA.S_oeis_a279040


end

-- BEGIN oeis-a279040.R1
section

namespace OMA.R_oeis_a279040_R1

open OMA.S_oeis_a279040

/-- The finite computation exhibiting the maximal term. -/
def H1 : Prop := T 503222

/-- The unbounded maximality assertion. -/
def H2 : Prop := ∀ m : ℕ, T m → m ≤ 503222
end OMA.R_oeis_a279040_R1
end
-- STEP oeis-a279040.R1.H1
example : OMA.R_oeis_a279040_R1.H1 := by
  unfold OMA.R_oeis_a279040_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a279040.R1.H1
-- END oeis-a279040.R1

-- ANC S oeis-a279884
section

/-!
# A279884: (prime(n) - 1)^(prime(n) + 1) + 1

Source: https://oeis.org/A279884

Conjecture (OEIS A279884):
If `n ≥ 1` and `(n - 1)^(n + 1) + 1` is prime, then `n` must be prime.

Conventions:
- Offset: `1`.
- Small `n ≥ 1` for which `(n - 1)^(n + 1) + 1` is prime: `n = 2, 3, 31, ...` (all prime).
- Requiring `1 ≤ n` ensures natural-number subtraction `n - 1` is exact.
-/

namespace OMA.S_oeis_a279884

/-- The expression `(n - 1)^(n + 1) + 1` associated with OEIS A279884. -/
def f (n : ℕ) : ℕ :=
  (n - 1) ^ (n + 1) + 1

/-- Conjecture: for `n ≥ 1`, if `(n - 1)^(n + 1) + 1` is prime, then `n` is prime. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → Nat.Prime (f n) → Nat.Prime n := by
  sorry

end OMA.S_oeis_a279884


end

-- BEGIN oeis-a279884.R1
section

-- Reduction oeis-a279884.R1 of the OEIS A279884 conjecture
-- ((n-1)^(n+1)+1 prime implies n prime).
-- Credit: @sntntHb
-- Sketch: write x = n - 1, so f n = x^(n+1) + 1. If n is composite, either
--  * n is even (n >= 4): then n+1 is odd, so x + 1 = n divides x^(n+1) + 1 (H1, elementary);
--  * n is odd and n+1 = 2^a * m with m > 1 odd: then x^(2^a) + 1 is a proper divisor
--    of x^(n+1) + 1 (H2, elementary);
--  * n + 1 = 2^k: then f n = (2^k - 2)^(2^k) + 1 is a generalized Fermat number
--    and no algebraic factorisation is available. This family is the open core (H3).
-- A computer check (gmpy2 probable-prime test) found no prime f(2^k - 1) with 2^k - 1
-- composite for k <= 12.

namespace OMA.R_oeis_a279884_R1

/-- Even composite indices: `n` divides `f n`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n → ¬ Nat.Prime (OMA.S_oeis_a279884.f n)

/-- Odd indices with `n + 1` not a power of two: `f n` has an algebraic factor. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (∀ k : ℕ, n + 1 ≠ 2 ^ k) →
    ¬ Nat.Prime (OMA.S_oeis_a279884.f n)

/-- The open core: composite Mersenne-type indices `2^k - 1`. -/
def H3 : Prop := ∀ k : ℕ, ¬ Nat.Prime (2 ^ k - 1) →
    ¬ Nat.Prime (OMA.S_oeis_a279884.f (2 ^ k - 1))
end OMA.R_oeis_a279884_R1
end
-- STEP oeis-a279884.R1.H1
example : OMA.R_oeis_a279884_R1.H1 := by
  unfold OMA.R_oeis_a279884_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a279884.R1.H1
-- STEP oeis-a279884.R1.H2
example : OMA.R_oeis_a279884_R1.H2 := by
  unfold OMA.R_oeis_a279884_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a279884.R1.H2
-- END oeis-a279884.R1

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
