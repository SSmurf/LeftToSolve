import Mathlib
set_option maxHeartbeats 40000

-- ANC S oeis-a221902
section

/-!
# A221902: Primes of the form 2*n^2 + 10*n + 3.

Source: https://oeis.org/A221902
Credit: @cjchaffin

Conjecture (stated on the OEIS page): After the first term, `2^a(n) - 1` is not prime; in other words, these primes (except 31) are included in A054723.

Conventions:
- The terms `a(n)` are the primes `2*n^2 + 10*n + 3` with `n ≥ 1`: the OEIS Mathematica and
  Magma programs both let `n` run from 1, and the data starts at a value for a positive `n`.
  The value at `n = 0` is the prime `3`, which is not a term (and `2^3 - 1` is prime).
- The excluded first term `31` becomes the hypothesis `f n ≠ 31` (`2^31 - 1` is prime).
-/

namespace OMA.S_oeis_a221902

/-- The quadratic `2*n^2 + 10*n + 3`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 10 * n + 3

theorem main : ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 31 → ¬ (2 ^ f n - 1).Prime := by
  sorry

end OMA.S_oeis_a221902


end

-- BEGIN oeis-a221902.R1
section

-- Reduction oeis-a221902.R1 of A221902: for the primes p = 2n^2 + 10n + 3, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A221902 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 10n + 3 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a221902_R1

open OMA.S_oeis_a221902

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 31 → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 31 → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega
end OMA.R_oeis_a221902_R1
end
-- STEP oeis-a221902.R1.H2
example : OMA.R_oeis_a221902_R1.H2 := by
  unfold OMA.R_oeis_a221902_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a221902.R1.H2
-- END oeis-a221902.R1

-- ANC S oeis-a221903
section

/-!
# A221903: Primes of the form 2*n^2 + 42*n + 19.

Source: https://oeis.org/A221903
Credit: @cjchaffin

Conjecture (stated on the OEIS page): `2^a(n) - 1` is not prime; in other words, these primes are included in A054723.

Conventions:
- The terms `a(n)` are the primes `2*n^2 + 42*n + 19` with `n ≥ 1`: the OEIS Mathematica and
  Magma programs both let `n` run from 1, and the data starts at a value for a positive `n`.
  The value at `n = 0` is the prime `19`, which is not a term (and `2^19 - 1` is prime).
-/

namespace OMA.S_oeis_a221903

/-- The quadratic `2*n^2 + 42*n + 19`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 + 42 * n + 19

theorem main : ∀ n : ℕ, 1 ≤ n → (f n).Prime → ¬ (2 ^ f n - 1).Prime := by
  sorry

end OMA.S_oeis_a221903


end

-- BEGIN oeis-a221903.R1
section

-- Reduction oeis-a221903.R1 of A221903: for the primes p = 2n^2 + 42n + 19, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A221903 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 42n + 19 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a221903_R1

open OMA.S_oeis_a221903

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega
end OMA.R_oeis_a221903_R1
end
-- STEP oeis-a221903.R1.H2
example : OMA.R_oeis_a221903_R1.H2 := by
  unfold OMA.R_oeis_a221903_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a221903.R1.H2
-- END oeis-a221903.R1

-- ANC S oeis-a223732
section

/-!
# A223732: Positive numbers that are the sum of three nonzero squares with no common factor > 1 in exactly one way.

Source: https://oeis.org/A223732
Credit: @EtienneLefranc

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a223732

/-- Ways to write `n` as a sum of three nonzero squares with no common factor > 1,
counted as unordered triples `x ≤ y ≤ z`. -/
def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1}

/-- `n` is a term of A223732: a positive number that is the sum of three nonzero squares
with no common factor > 1 in exactly one way. -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ (reps n).encard = 1

/-- Conjecture (Alois P. Heinz): 793 = 6^2 + 9^2 + 26^2 is the largest element of this sequence. -/

theorem main : IsTerm 793 ∧ ∀ n : ℕ, IsTerm n → n ≤ 793 := by
  sorry

end OMA.S_oeis_a223732



end

-- BEGIN oeis-a223732.R1
section

-- Reduction oeis-a223732.R1 of A223732: sums of three nonzero coprime squares in exactly one way
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a223732: a kernel-checkable range above the conjectured largest term, and the open rest

* `H1`: `793` is a term and no `n` with `793 < n ≤ 3000` is one. Finite, proved in the Lean kernel.
* `H2`: no `n > 3000` is a term. This is the open part of the conjecture.
-/

namespace OMA.R_oeis_a223732_R1

open OMA.S_oeis_a223732

/-- Kernel-checkable: `793` is a term, and no `n` with `793 < n ≤ 3000` is. -/
def H1 : Prop :=
  IsTerm 793 ∧ ∀ n : ℕ, 793 < n → n ≤ 3000 → ¬ IsTerm n

/-- The open part: no term above `3000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → ¬ IsTerm n
end OMA.R_oeis_a223732_R1
end
-- STEP oeis-a223732.R1.H1
example : OMA.R_oeis_a223732_R1.H1 := by
  unfold OMA.R_oeis_a223732_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a223732.R1.H1
-- END oeis-a223732.R1

-- ANC S oeis-a223733
section

/-!
# A223733: Positive numbers that are the sum of three nonzero squares with no common factor > 1 in exactly two ways.

Source: https://oeis.org/A223733
Credit: @EtienneLefranc

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a223733

/-- Ways to write `n` as a sum of three nonzero squares with no common factor > 1,
counted as unordered triples `x ≤ y ≤ z`. -/
def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1}

/-- `n` is a term of A223733: a positive number that is the sum of three nonzero squares
with no common factor > 1 in exactly two ways. -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ (reps n).encard = 2

/-- Conjecture (Alois P. Heinz): a(147) = 1885 = 16^2 + 27^2 + 30^2 = 12^2 + 29^2 + 30^2 is the largest element
of this sequence. Here `a(147) = 1885` means `1885` is a term and exactly 147 terms are `≤ 1885`. -/

theorem main :
    IsTerm 1885 ∧ {n : ℕ | n ≤ 1885 ∧ IsTerm n}.ncard = 147 ∧
      ∀ n : ℕ, IsTerm n → n ≤ 1885 := by
  sorry

end OMA.S_oeis_a223733



end

-- BEGIN oeis-a223733.R1
section

-- Reduction oeis-a223733.R1 of A223733: sums of three nonzero coprime squares in exactly two ways
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a223733: a kernel-checkable range above the conjectured largest term, and the open rest

* `H1`: `1885` is a term and no `n` with `1885 < n ≤ 4000` is one. Finite, proved in the Lean kernel.
* `H2`: exactly 147 terms are `≤ 1885`. Finite (a longer kernel computation).
* `H3`: no `n > 4000` is a term. This is the open part of the conjecture.
-/

namespace OMA.R_oeis_a223733_R1

open OMA.S_oeis_a223733

/-- Kernel-checkable: `1885` is a term, and no `n` with `1885 < n ≤ 4000` is. -/
def H1 : Prop :=
  IsTerm 1885 ∧ ∀ n : ℕ, 1885 < n → n ≤ 4000 → ¬ IsTerm n

/-- Finite: exactly 147 terms are `≤ 1885`. -/
def H2 : Prop :=
  {n : ℕ | n ≤ 1885 ∧ IsTerm n}.ncard = 147

/-- The open part: no term above `4000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 4000 < n → ¬ IsTerm n
end OMA.R_oeis_a223733_R1
end
-- STEP oeis-a223733.R1.H1
example : OMA.R_oeis_a223733_R1.H1 := by
  unfold OMA.R_oeis_a223733_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a223733.R1.H1
-- STEP oeis-a223733.R1.H2
example : OMA.R_oeis_a223733_R1.H2 := by
  unfold OMA.R_oeis_a223733_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a223733.R1.H2
-- END oeis-a223733.R1

-- ANC S oeis-a223734
section

/-!
# A223734: Positive numbers that are the sum of three nonzero squares with no common factor > 1 in exactly three ways.

Source: https://oeis.org/A223734
Credit: @EtienneLefranc

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a223734

/-- Ways to write `n` as a sum of three nonzero squares with no common factor > 1,
counted as unordered triples `x ≤ y ≤ z`. -/
def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1}

/-- `n` is a term of A223734: a positive number that is the sum of three nonzero squares
with no common factor > 1 in exactly three ways. -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ (reps n).encard = 3

/-- Conjecture (Alois P. Heinz): a(185) = 4075 = 31^2 + 33^2 + 45^2 = 23^2 + 39^2 + 45^2 = 5^2 + 9^2 + 63^2 is the largest element
of this sequence. Here `a(185) = 4075` means `4075` is a term and exactly 185 terms are `≤ 4075`. -/

theorem main :
    IsTerm 4075 ∧ {n : ℕ | n ≤ 4075 ∧ IsTerm n}.ncard = 185 ∧
      ∀ n : ℕ, IsTerm n → n ≤ 4075 := by
  sorry

end OMA.S_oeis_a223734



end

-- BEGIN oeis-a223734.R1
section

-- Reduction oeis-a223734.R1 of A223734: sums of three nonzero coprime squares in exactly three ways
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a223734: a kernel-checkable range above the conjectured largest term, and the open rest

* `H1`: `4075` is a term and no `n` with `4075 < n ≤ 6000` is one. Finite, proved in the Lean kernel.
* `H2`: exactly 185 terms are `≤ 4075`. Finite (a longer kernel computation).
* `H3`: no `n > 6000` is a term. This is the open part of the conjecture.
-/

namespace OMA.R_oeis_a223734_R1

open OMA.S_oeis_a223734

/-- Kernel-checkable: `4075` is a term, and no `n` with `4075 < n ≤ 6000` is. -/
def H1 : Prop :=
  IsTerm 4075 ∧ ∀ n : ℕ, 4075 < n → n ≤ 6000 → ¬ IsTerm n

/-- Finite: exactly 185 terms are `≤ 4075`. -/
def H2 : Prop :=
  {n : ℕ | n ≤ 4075 ∧ IsTerm n}.ncard = 185

/-- The open part: no term above `6000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 < n → ¬ IsTerm n
end OMA.R_oeis_a223734_R1
end
-- STEP oeis-a223734.R1.H1
example : OMA.R_oeis_a223734_R1.H1 := by
  unfold OMA.R_oeis_a223734_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a223734.R1.H1
-- STEP oeis-a223734.R1.H2
example : OMA.R_oeis_a223734_R1.H2 := by
  unfold OMA.R_oeis_a223734_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a223734.R1.H2
-- END oeis-a223734.R1

-- ANC S oeis-a224274
section

/-!
# A224274: a(n) = binomial(4*n,n)/4

Source: https://oeis.org/A224274
Credit: @niclorusso

Conjecture (in the comments of A224274): a(n) == 1 (mod n^3) iff n is an odd prime.

Conventions:
* The sequence has offset 1: a(n) = binomial(4n, n) / 4 for n >= 1. The division is exact, since
  binomial(4n, n) = 4 * binomial(4n - 1, n - 1).
* The congruence is `Nat.ModEq (n ^ 3) (a n) 1`.
* n ranges over n >= 2. For n = 1 every integer is congruent to 1 modulo 1^3 = 1, so the
  equivalence would fail for the trivial reason that 1 is not prime; the conjecture is about the
  moduli n^3 with n > 1.
-/

namespace OMA.S_oeis_a224274

/-- A224274: `a n = binomial(4n, n) / 4` (an exact division for `n >= 1`). -/
def a (n : ℕ) : ℕ := (4 * n).choose n / 4

/-- The conjecture on A224274: for `n >= 2`, `a(n) == 1 (mod n^3)` if and only if `n` is an odd
prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ((a n ≡ 1 [MOD n ^ 3]) ↔ (n.Prime ∧ Odd n)) := by
  sorry

end OMA.S_oeis_a224274


end

-- BEGIN oeis-a224274.R1
section

/-! The conjecture recorded at OEIS A224274 is an equivalence: for `n ≥ 2`,
`a(n) = binomial(4n, n) / 4 ≡ 1 (mod n^3)` if and only if `n` is an odd prime.

The forward direction (every odd prime satisfies the congruence) is classical: since
`binomial(4p, p) = 4 * binomial(4p - 1, p - 1)`, it says `binomial(4p - 1, p - 1) ≡ 1 (mod p^3)`,
a case of the theorems of Wolstenholme, Ljunggren and Jacobsthal on `binomial(ap, bp)`
modulo `p^3` for `p ≥ 5`; for `p = 3` it is the computation `a(3) = 55 ≡ 1 (mod 27)`.
It is `H1`.

The backward direction (the congruence forces `n` to be an odd prime), a converse of
Wolstenholme type, is the open part of the conjecture. It is `H2`. -/

namespace OMA.R_oeis_a224274_R1

/-- The classical direction: every odd prime `p` satisfies `a(p) ≡ 1 (mod p^3)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → OMA.S_oeis_a224274.a p ≡ 1 [MOD p ^ 3]

/-- The open direction: for `n ≥ 2`, `a(n) ≡ 1 (mod n^3)` forces `n` to be an odd prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3] → n.Prime ∧ Odd n
end OMA.R_oeis_a224274_R1
end
-- STEP oeis-a224274.R1.H1
example : OMA.R_oeis_a224274_R1.H1 := by
  unfold OMA.R_oeis_a224274_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a224274.R1.H1
-- END oeis-a224274.R1

-- ANC S oeis-a224487
section

/-!
# A224487: Least integer b > F(n) such that sum_{k=1}^n F(k)*b^{k-1} is prime, where F = A000045.

Source: https://oeis.org/A224487
Credit: @prasledi

Conjecture (Zhi-Wei Sun, in the COMMENTS of A224487): for any n > 1 we have a(n) < F(n+4);
moreover, there are infinitely many integers b > F(n) such that sum_{k=1}^n F(k)*b^{k-1} is
prime.

Formalization notes:
* F is Mathlib's `Nat.fib` (F(0) = 0, F(1) = F(2) = 1), which is A000045.
* `S n b = sum_{k=1}^n F(k) * b^(k-1)`, with b a natural number (b > F(n) >= 1).
* a(n) is the least b > F(n) with S n b prime, so a(n) < F(n+4) says exactly that some b with
  F(n) < b < F(n+4) makes S n b prime. This is stated directly, without the minimum.
* The second part is stated for every n > 1 as well: the set of b > F(n) with S n b prime is
  infinite.
* The definition reproduces the OEIS data a(2..15) = 2, 4, 4, 6, 10, 39, 102, 44, 165, 96, 154,
  446, 406, 714, and a(n) < F(n+4) holds there.
-/

namespace OMA.S_oeis_a224487

/-- `S n b = ∑_{k=1}^n F(k) * b^(k-1)`. -/
def S (n b : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.fib k * b ^ (k - 1)

/-- Sun's conjecture on A224487 (both parts). -/
theorem main :
    (∀ n : ℕ, 1 < n → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime) ∧
      (∀ n : ℕ, 1 < n → {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite) := by
  sorry

end OMA.S_oeis_a224487


end

-- BEGIN oeis-a224487.R1
section

-- Reduction oeis-a224487.R1 of A224487: least b > F(n) with sum_{k=1}^n F(k)*b^(k-1) prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a224487: a kernel-checkable initial range, and the open rest

* `H1`: part 1 of the conjecture for `n ≤ 6`. Finite, proved in the Lean kernel by checked witnesses.
* `H2`: part 1 for every `n > 7`. Open.
* `H3`: part 2 (infinitely many prime values for each `n > 1`). Open.
-/

namespace OMA.R_oeis_a224487_R1

open OMA.S_oeis_a224487

/-- The finite range of part 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 6 → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime

/-- The open rest of part 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime

/-- Part 2, unchanged. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite
end OMA.R_oeis_a224487_R1
end
-- STEP oeis-a224487.R1.H1
example : OMA.R_oeis_a224487_R1.H1 := by
  unfold OMA.R_oeis_a224487_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a224487.R1.H1
-- END oeis-a224487.R1

-- ANC S oeis-a227864
section

/-!
# A227864: Smallest base in which n's digital reversal is prime, or 0 if no such base exists

Source: https://oeis.org/A227864
Credit: @niclorusso

Conjecture 1 (in the comments of A227864): 0, 1 and 4 are the only values where there is no base
in which a digital reversal makes a prime.

Conventions:
* Bases are integers b >= 2. The digital reversal of n in base b reverses the base-b digits of n:
  `Nat.ofDigits b (Nat.digits b n).reverse` (`Nat.digits b n` lists the base-b digits of n, least
  significant first, with no leading zeros; leading zeros created by the reversal are dropped).
* n ranges over the natural numbers (offset 0); a(n) = 0 exactly when no base works.
* "the only values" is stated as a set equality.
-/

namespace OMA.S_oeis_a227864

/-- The digital reversal of `n` in base `b`. -/
def reversal (b n : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b n).reverse

/-- Conjecture 1 on A227864: the `n` whose digital reversal is prime in no base `b >= 2` are
exactly `0`, `1` and `4`. -/
theorem main : {n : ℕ | ¬ ∃ b : ℕ, 2 ≤ b ∧ (reversal b n).Prime} = {0, 1, 4} := by
  sorry

end OMA.S_oeis_a227864


end

-- BEGIN oeis-a227864.R1
section

-- Credit: @physbuzz
namespace OMA.R_oeis_a227864_R1
open OMA.S_oeis_a227864

lemma reversed_factor (b p : ℕ) (hp : p.Prime) (small : p < b) : reversal b (b*p) = p := by
  rw [reversal,Nat.digits_base_mul (hp.one_lt.trans small) hp.pos,Nat.digits_of_lt b p hp.ne_zero small]
  simp [Nat.ofDigits_cons]

theorem only_prime_square (n : ℕ) (hn : 2 ≤ n)
    (bad : ¬ ∃ b : ℕ, 2 ≤ b ∧ (reversal b n).Prime) : ∃ p : ℕ, p.Prime ∧ n = p^2 := by
  by_cases prime : n.Prime
  · apply False.elim
    apply bad
    refine ⟨n+1,by omega,?_⟩
    simpa [reversal,Nat.digits_of_lt (n+1) n prime.ne_zero (by omega)] using prime
  · let p := n.minFac
    let b := n/p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have mult : b*p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
    have cmp : p ≤ b := Nat.minFac_le_div (by omega) prime
    obtain lt|eq := lt_or_eq_of_le cmp
    · exact False.elim (bad ⟨b, hp.two_le.trans cmp,by rwa [← mult,reversed_factor b p hp lt]⟩)
    · exact ⟨p,hp,by rw [← mult,← eq,pow_two]⟩

lemma four_bad : ¬ ∃ b : ℕ, 2 ≤ b ∧ (reversal b 4).Prime := by
  rintro ⟨b,hb,h⟩
  by_cases big : 4 < b
  · exact (by decide : ¬Nat.Prime 4) (by simpa [reversal,Nat.digits_of_lt b 4 (by decide) big] using h)
  · interval_cases b <;> revert h <;> decide +kernel


/-- In a base between p and p² the square has exactly two digits. -/
lemma two_digit_reversal (p b : ℕ) (hp : 2 ≤ p) (lo : p < b) (hi : b ≤ p^2) :
    reversal b (p^2) = (p^2 % b)*b + p^2/b := by
  have pos : 0 < p^2/b := Nat.div_pos hi (by omega)
  have low : p^2/b < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
  have step := Nat.digits_def' (by omega : 1 < b) (by positivity : 0 < p^2)
  rw [reversal,step,Nat.digits_of_lt b _ (by omega) low]
  simp [Nat.ofDigits_cons,Nat.mul_comm,Nat.add_comm]

/-- A base larger than the square leaves a single composite digit. -/
lemma above_square (p b : ℕ) (hp : 2 ≤ p) (h : p^2 < b) :
    ¬(reversal b (p^2)).Prime := by
  simpa [reversal,Nat.digits_of_lt b (p^2) (by positivity) h]
    using (Nat.Prime.not_prime_pow (x := p) (by decide : 2 ≤ 2))

/-- The finite part asks for base certificates for the odd prime roots up to 2000. -/
def H1 : Prop := ∀ p : ℕ, 3 ≤ p → p ≤ 2000 → p.Prime →
    ∃ b : ℕ, 2 ≤ b ∧ (reversal b (p^2)).Prime

/-- If every two-digit candidate is composite, a large prime square has a witness
among the bases at most its root. Both base ranges are explicit and finite for each p. -/
def H2 : Prop := ∀ p : ℕ, 2000 < p → p.Prime →
    (∀ b : ℕ, p < b → b ≤ p^2 → ¬((p^2%b)*b + p^2/b).Prime) →
    ∃ b : ℕ, 2 ≤ b ∧ b ≤ p ∧ (reversal b (p^2)).Prime
end OMA.R_oeis_a227864_R1
end
-- STEP oeis-a227864.R1.H1
example : OMA.R_oeis_a227864_R1.H1 := by
  unfold OMA.R_oeis_a227864_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a227864.R1.H1
-- END oeis-a227864.R1

-- ANC S oeis-a228456
section

/-!
# OEIS A228456: Hankel determinants of A086618

Source: https://oeis.org/A228456
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the determinant of the `(n+1) × (n+1)` matrix with `(i, j)` entry `b(i + j)`,
`0 ≤ i, j ≤ n`, where `b = A086618`, `b(m) = ∑_{k=0}^{m} C(m, k)² C_k` (`C_k` Catalan).
Conjectures (Sun, OEIS entry): (i) `a(n)` is always positive and odd, and not `≡ 7 (mod 8)`;
(ii) `a(n)^(1/n²) → 9/4`.

Conventions:
* `n ≥ 0` in (i), and the limit in (ii) is over `n → ∞` (`n ≥ 1`).
-/

namespace OMA.S_oeis_a228456

open Filter Topology

/-- A086618. -/
def b (m : ℕ) : ℤ := ∑ k ∈ Finset.range (m + 1), ((m.choose k) ^ 2 * catalan k : ℕ)

/-- The Hankel determinant `a(n)`. -/
def a (n : ℕ) : ℤ := (Matrix.of fun i j : Fin (n + 1) => b (i + j)).det

/-- Conjectures (i) and (ii). -/
theorem main :
    (∀ n : ℕ, 0 < a n ∧ Odd (a n) ∧ a n % 8 ≠ 7) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 (9 / 4)) := by
  sorry

end OMA.S_oeis_a228456


end

-- BEGIN oeis-a228456.R1
section

/-!
# Beach's bounds and the last residue class of A228456

Christopher Beach's preprint proves the two-sided determinant estimate H1 and
the congruence law modulo four. H2 isolates only the part of that congruence
law needed here. H3 is the residual class, where the determinant must be three
modulo eight. We derive the normalized limit by a squeeze between two
vanishing-exponent powers, including the positivity needed for real powers.

Reference: C. Beach, https://doi.org/10.5281/zenodo.24438853.
-/
namespace OMA.R_oeis_a228456_R1

open Filter Topology
open OMA.S_oeis_a228456

/-- Beach's two-sided estimate for the determinant. -/
def H1 : Prop := ∀ n : ℕ,
  (9 / 4 : ℝ) ^ (n ^ 2) / 4 ^ n ≤ (a n : ℝ) ∧
  (a n : ℝ) ≤ 9 ^ n * (9 / 4 : ℝ) ^ (n ^ 2)

/-- The three index classes already determined sufficiently modulo four. -/
def H2 : Prop := ∀ n : ℕ, n % 4 ≠ 1 → a n % 4 = 1

/-- The remaining index class modulo four, now at the required precision. -/
def H3 : Prop := ∀ m : ℕ, a (4 * m + 1) % 8 = 3

lemma root_linear (c : ℝ) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    (c ^ n) ^ ((1 : ℝ) / (n : ℝ)^2) = c ^ ((1 : ℝ) / n) := by
  rw [← Real.rpow_natCast_mul hc]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma root_quadratic (c : ℝ) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    (c ^ (n^2)) ^ ((1 : ℝ) / (n : ℝ)^2) = c := by
  rw [one_div, ← Nat.cast_pow]
  exact Real.pow_rpow_inv_natCast hc (pow_ne_zero _ hn.ne')

lemma root_const_limit (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ => c ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
  have h := (Real.continuousAt_const_rpow (b := (0:ℝ)) hc).tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [Function.comp_def] using h

lemma growth_of_bounds (h1 : H1) :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ)^2))
      atTop (𝓝 (9 / 4)) := by
  have lo : Tendsto (fun n : ℕ => (9 / 4 : ℝ) / 4 ^ ((1 : ℝ) / n))
      atTop (𝓝 (9 / 4)) := by
    have h := (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (9 / 4 : ℝ))).div
      (root_const_limit 4 (by norm_num)) (by norm_num)
    change Tendsto (fun n : ℕ => (9 / 4 : ℝ) / (4 : ℝ) ^ ((1 : ℝ) / n)) atTop
      (𝓝 ((9 / 4 : ℝ) / 1)) at h
    simpa only [div_one] using h
  have hi : Tendsto (fun n : ℕ => (9:ℝ) ^ ((1 : ℝ) / n) * (9 / 4 : ℝ))
      atTop (𝓝 (9 / 4)) := by
    simpa using (root_const_limit 9 (by norm_num)).mul_const (9 / 4 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := Real.rpow_le_rpow (by positivity) (h1 n).1
      (by positivity : 0 ≤ (1:ℝ) / (n:ℝ)^2)
    rwa [Real.div_rpow (by positivity) (by positivity), root_quadratic _ (by norm_num) hn,
      root_linear _ (by norm_num) hn] at h
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have ha : 0 ≤ (a n : ℝ) := le_trans (by positivity) (h1 n).1
    have h := Real.rpow_le_rpow ha (h1 n).2
      (by positivity : 0 ≤ (1:ℝ) / (n:ℝ)^2)
    rwa [Real.mul_rpow (by positivity) (by positivity), root_linear _ (by norm_num) hn,
      root_quadratic _ (by norm_num) hn] at h
end OMA.R_oeis_a228456_R1
end
-- STEP oeis-a228456.R1.H2
example : OMA.R_oeis_a228456_R1.H2 := by
  unfold OMA.R_oeis_a228456_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228456.R1.H2
-- STEP oeis-a228456.R1.H3
example : OMA.R_oeis_a228456_R1.H3 := by
  unfold OMA.R_oeis_a228456_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228456.R1.H3
-- END oeis-a228456.R1

-- ANC S oeis-a228574
section

/-!
# A228574: Determinant of the 2*n X 2*n matrix with (i,j)-entry equal to 1 or 0 according as i + j is a prime congruent to 1 mod 4 or not.

Source: https://oeis.org/A228574
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228574 (Zhi-Wei Sun, Aug 25 2013): Conjecture:
a(2*n-1) = 0 for all n > 0, and a(2*n) is nonzero when n > 9.

Conventions:
* The sequence has offset 1 (data 0, 1, 0, 1, 0, 16, 0, 1, 0, 1, 0, 6561, ...).
* The matrix has rows and columns indexed by `Fin n`; the index i of the OEIS name (from 1 to n)
  is `i.val + 1`. The entries are integers and the determinant is `Matrix.det`.
-/

namespace OMA.S_oeis_a228574

/-- A228574: the determinant of the matrix in the OEIS name. -/
noncomputable def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of (fun i j : Fin (2 * n) =>
    if (i.val + 1 + (j.val + 1)).Prime ∧ (i.val + 1 + (j.val + 1)) % 4 = 1
      then (1 : ℤ) else 0))

/-- The conjecture recorded in A228574. -/
theorem main : (∀ n : ℕ, 0 < n → a (2 * n - 1) = 0) ∧ ∀ n : ℕ, 9 < n → a (2 * n) ≠ 0 := by
  sorry

end OMA.S_oeis_a228574


end

-- BEGIN oeis-a228574.R1
section

-- Reduction oeis-a228574.R1 of A228574: Determinant of the 2n X 2n prime-sum (1 mod 4) matrix
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a228574: the odd-index zeros, and the nonvanishing of the even-index terms

`main` is the conjunction of Sun's two claims. They are independent, so each is its own step.

* `H1`: a(2n-1) = 0 for every n > 0. Write m = 2(2n-1) for the matrix size. An entry is nonzero
  only when i + j is odd and i + j = 1 (mod 4), so the n rows with i = 1 (mod 4) are supported
  on the n - 1 columns with j = 0 (mod 4). Those rows are linearly dependent and the
  determinant vanishes.
* `H2`: a(2n) is nonzero for every n > 9. This is the open part.
-/

namespace OMA.R_oeis_a228574_R1

/-- The odd-index terms vanish. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → OMA.S_oeis_a228574.a (2 * n - 1) = 0

/-- The even-index terms are nonzero beyond n = 9. -/
def H2 : Prop := ∀ n : ℕ, 9 < n → OMA.S_oeis_a228574.a (2 * n) ≠ 0
end OMA.R_oeis_a228574_R1
end
-- STEP oeis-a228574.R1.H1
example : OMA.R_oeis_a228574_R1.H1 := by
  unfold OMA.R_oeis_a228574_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228574.R1.H1
-- END oeis-a228574.R1

-- ANC S oeis-a228947
section

/-!
# OEIS A228947: a(n) = sigma(n) - phi(n) - n

Source: https://oeis.org/A228947 (OEIS Foundation, CC BY-SA 4.0)
Credit: @sntntHb

The sequence is `a(n) = sigma(n) - phi(n) - n` with offset 1, where `sigma` is the sum of
divisors and `phi` is Euler's totient function (the values can be negative, e.g. `a(1) = -1`).
The entry records the formula line:

  a(n) = 0  <=>  n = 2 (conjectured).

We formalize this conjecture: for every `n ≥ 1`, the integer `sigma(n) - phi(n) - n` vanishes
if and only if `n = 2`.
-/

namespace OMA.S_oeis_a228947

/-- `a(n) = sigma(n) - phi(n) - n`, computed in the integers. -/
def a (n : ℕ) : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - (Nat.totient n : ℤ) - (n : ℤ)

/-- For `n ≥ 1`, `a(n) = 0` exactly when `n = 2`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n = 2) := by
  sorry

end OMA.S_oeis_a228947


end

-- BEGIN oeis-a228947.R1
section

namespace OMA.R_oeis_a228947_R1

open OMA.S_oeis_a228947 ArithmeticFunction

def H1 : Prop := ∀ m : ℕ, Odd m → m.primeFactors.card = 2 →
  ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m : ℕ, Odd m → m.primeFactors.card = 3 →
  ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H3 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card →
  ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- `φ (2 k) ≤ k`. -/
lemma totient_two_mul_le (k : ℕ) : Nat.totient (2 * k) ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | hk
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp at hj
        subst hj
        simp
      · have h2 : 2 ∣ 2 * j := dvd_mul_right 2 j
        have hk : k = 2 * j := by omega
        rw [hk, Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2]
        have := ih j (by omega)
        omega
    · have hc : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk
      rw [Nat.totient_mul hc, Nat.totient_two, one_mul]
      exact Nat.totient_le k

/-- Even `n ≥ 4`: `a n > 0`. -/
lemma a_pos_of_even {n : ℕ} (he : Even n) (h4 : 4 ≤ n) : 0 < a n := by
  obtain ⟨k, rfl⟩ := he
  have hk : 2 ≤ k := by omega
  have hsig : 1 + k + (k + k) ≤ sigma 1 (k + k) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hsub : ({1, k} : Finset ℕ) ⊆ (k + k).properDivisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with rfl | rfl
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨⟨2, by ring⟩, by omega⟩
    have h1k : (1 : ℕ) ≠ k := by omega
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    rw [Finset.sum_pair h1k] at hle
    omega
  have hphi : Nat.totient (k + k) ≤ k := by
    have := totient_two_mul_le k
    rwa [two_mul] at this
  unfold a
  push_cast
  omega

/-- For odd `n` that is not a square, `σ n` is even: the divisors pair up as `d, n / d`. -/
lemma sigma_even_of_odd_nonsq {n : ℕ} (hn : Odd n) (hsq : ∀ m, m * m ≠ n) :
    Even (sigma 1 n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) ⟨0, rfl⟩
  rw [sigma_one_apply, ← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := Nat.mem_divisors.mp hd
    have hodd_d : Odd d := Odd.of_dvd_nat hn hd'.1
    have hodd_q : Odd (n / d) := Odd.of_dvd_nat hn (Nat.div_dvd_of_dvd hd'.1)
    rw [(ZMod.natCast_eq_one_iff_odd).mpr hodd_d, (ZMod.natCast_eq_one_iff_odd).mpr hodd_q]
    decide
  · intro d hd _ heq
    have hd' := Nat.mem_divisors.mp hd
    apply hsq d
    calc d * d = d * (n / d) := by rw [heq]
      _ = n := Nat.mul_div_cancel' hd'.1
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn0

/-- Odd `n ≥ 3` that is not a square: `a n` is odd. -/
lemma a_ne_zero_of_odd_nonsq {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (hsq : ∀ m, m * m ≠ n) :
    a n ≠ 0 := by
  obtain ⟨x, hx⟩ := sigma_even_of_odd_nonsq hn hsq
  obtain ⟨y, hy⟩ := Nat.totient_even (by omega : 2 < n)
  obtain ⟨z, hz⟩ := hn
  unfold a
  rw [hx, hy, hz]
  push_cast
  omega

lemma geom_two {p : ℕ} (hp : 3 ≤ p) (k : ℕ) : 2 * (∑ i ∈ Finset.range k, p ^ i) + 1 ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    nlinarith

/-- Odd prime powers: `σ (p ^ k) < p ^ k + φ (p ^ k)`. -/
lemma a_neg_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) : a (p ^ k) < 0 := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hs : sigma 1 (p ^ (j + 1)) = (∑ i ∈ Finset.range j, p ^ i) + p ^ j + p ^ (j + 1) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ]
  have ht : Nat.totient (p ^ (j + 1)) = p ^ j * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega)]
    simp
  have hg := geom_two h3 j
  have h2 : p ^ j * 2 ≤ p ^ j * (p - 1) := Nat.mul_le_mul_left _ (by omega)
  have hnat : sigma 1 (p ^ (j + 1)) < p ^ (j + 1) + Nat.totient (p ^ (j + 1)) := by
    rw [hs, ht]
    omega
  unfold a
  omega
end OMA.R_oeis_a228947_R1
end
-- STEP oeis-a228947.R1.H1
example : OMA.R_oeis_a228947_R1.H1 := by
  unfold OMA.R_oeis_a228947_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228947.R1.H1
-- STEP oeis-a228947.R1.H2
example : OMA.R_oeis_a228947_R1.H2 := by
  unfold OMA.R_oeis_a228947_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228947.R1.H2
-- END oeis-a228947.R1

-- ANC S oeis-a236102
section

/-!
# A236102: Numbers whose divisors are partition numbers

Source: https://oeis.org/A236102
Credit: @niclorusso

Conjecture (in the comments of A236102): the only composite numbers in this sequence are 15, 22,
and 77.

Conventions:
* The partition numbers are p(m) = the number of partitions of m (A000041: 1, 1, 2, 3, 5, 7, 11,
  15, 22, ...), here `Fintype.card (Nat.Partition m)`.
* n is a term when every positive divisor of n (`Nat.divisors n`) is a partition number.
* A composite number is a natural number n > 1 that is not prime.
* "the only composite numbers" is stated as a set equality.
-/

namespace OMA.S_oeis_a236102

/-- `x` is a partition number: `x = p(m)` for some `m`. -/
def IsPartitionNumber (x : ℕ) : Prop :=
  ∃ m : ℕ, Fintype.card (Nat.Partition m) = x

/-- `n` is a term of A236102: all divisors of `n` are partition numbers. -/
def IsTerm (n : ℕ) : Prop :=
  ∀ d ∈ n.divisors, IsPartitionNumber d

/-- The conjecture on A236102: the composite terms are exactly `15`, `22` and `77`. -/
theorem main : {n : ℕ | 1 < n ∧ ¬ n.Prime ∧ IsTerm n} = {15, 22, 77} := by
  sorry

end OMA.S_oeis_a236102


end

-- BEGIN oeis-a236102.R1
section

-- Reduction oeis-a236102.R1 of A236102: Numbers whose divisors are partition numbers.
-- Credit: @PedroFilipeCruz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a236102_R1

open OMA.S_oeis_a236102

-- Open core: if q * b is a partition number with q a prime partition number and b > 1 a partition
-- number, then q * b is one of six values (checked numerically for every p(m) with m up to 12000).
def H1 : Prop :=
  ∀ q b : ℕ, q.Prime → 1 < b → IsPartitionNumber q → IsPartitionNumber b →
    IsPartitionNumber (q * b) → q * b ∈ ({15, 22, 30, 77, 231, 385} : Finset ℕ)

-- p(m) is strictly increasing from m = 1 on.
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → Fintype.card (Nat.Partition m) < Fintype.card (Nat.Partition (m + 1))

-- The first values of p(m) (A000041).
def H3 : Prop :=
  Fintype.card (Nat.Partition 0) = 1 ∧ Fintype.card (Nat.Partition 1) = 1 ∧
  Fintype.card (Nat.Partition 2) = 2 ∧ Fintype.card (Nat.Partition 3) = 3 ∧
  Fintype.card (Nat.Partition 4) = 5 ∧ Fintype.card (Nat.Partition 5) = 7 ∧
  Fintype.card (Nat.Partition 6) = 11 ∧ Fintype.card (Nat.Partition 7) = 15 ∧
  Fintype.card (Nat.Partition 8) = 22 ∧ Fintype.card (Nat.Partition 9) = 30 ∧
  Fintype.card (Nat.Partition 10) = 42 ∧ Fintype.card (Nat.Partition 11) = 56 ∧
  Fintype.card (Nat.Partition 12) = 77

lemma mono_of_H2 (h2 : H2) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    Fintype.card (Nat.Partition k) ≤ Fintype.card (Nat.Partition m) := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih => exact ih.trans (h2 m (hk.trans hkm)).le

lemma not_pn (h2 : H2) (h0 : Fintype.card (Nat.Partition 0) = 1)
    (h1 : Fintype.card (Nat.Partition 1) = 1) {k x : ℕ} (hk : 1 ≤ k)
    (hlo : Fintype.card (Nat.Partition k) < x) (hhi : x < Fintype.card (Nat.Partition (k + 1))) :
    ¬ IsPartitionNumber x := by
  rintro ⟨m, hm⟩
  rcases Nat.lt_or_ge k m with h | h
  · have := mono_of_H2 h2 (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ m)
    omega
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have := mono_of_H2 h2 (le_refl 1) hk
      omega
    · have := mono_of_H2 h2 hm0 h
      omega
end OMA.R_oeis_a236102_R1
end
-- STEP oeis-a236102.R1.H2
example : OMA.R_oeis_a236102_R1.H2 := by
  unfold OMA.R_oeis_a236102_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a236102.R1.H2
-- STEP oeis-a236102.R1.H3
example : OMA.R_oeis_a236102_R1.H3 := by
  unfold OMA.R_oeis_a236102_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a236102.R1.H3
-- END oeis-a236102.R1
