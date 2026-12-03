import Mathlib
set_option maxHeartbeats 40000

-- BEGIN oeis-a220431.R1

-- Reduction oeis-a220431.R1 of A220431: Number of ways to write n=x+y (x>0, y>0) with 3x-1, 3x+1 and xy-1 all prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a220431: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1003`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1003`. This is the open conjecture.
-/

namespace OMA.R_oeis_a220431_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 1003 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (3 * x - 1).Prime ∧ (3 * x + 1).Prime ∧ (x * y - 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 1003 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (3 * x - 1).Prime ∧ (3 * x + 1).Prime ∧ (x * y - 1).Prime
end OMA.R_oeis_a220431_R1
-- STEP oeis-a220431.R1.H1
example : OMA.R_oeis_a220431_R1.H1 := by
  unfold OMA.R_oeis_a220431_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a220431.R1.H1
-- END oeis-a220431.R1

-- BEGIN oeis-a220455.R1

-- Reduction oeis-a220455.R1 of A220455: Number of ways to write n=x+y (x>0, y>0) with 3x-2, 3x+2 and 2xy+1 all prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a220455: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1007`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1007`. This is the open conjecture.
-/

namespace OMA.R_oeis_a220455_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 1007 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * y + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 < n → 1007 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * y + 1).Prime
end OMA.R_oeis_a220455_R1
-- STEP oeis-a220455.R1.H1
example : OMA.R_oeis_a220455_R1.H1 := by
  unfold OMA.R_oeis_a220455_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a220455.R1.H1
-- END oeis-a220455.R1

-- BEGIN oeis-a220554.R1

-- Reduction oeis-a220554.R1 of A220554: Number of ways to write 2n = p+q (q>0) with p, 2p+1 and (p-1)^2+q^2 all prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a220554: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 638`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 638`. This is the open conjecture.
-/

namespace OMA.R_oeis_a220554_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 638 →
    ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧
    p.Prime ∧ (2 * p + 1).Prime ∧ ((p - 1) ^ 2 + q ^ 2).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 638 < n →
    ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧
    p.Prime ∧ (2 * p + 1).Prime ∧ ((p - 1) ^ 2 + q ^ 2).Prime
end OMA.R_oeis_a220554_R1
-- STEP oeis-a220554.R1.H1
example : OMA.R_oeis_a220554_R1.H1 := by
  unfold OMA.R_oeis_a220554_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a220554.R1.H1
-- END oeis-a220554.R1

-- BEGIN oeis-a221902.R1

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

-- BEGIN oeis-a221903.R1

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

-- BEGIN oeis-a223732.R1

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

-- BEGIN oeis-a223733.R1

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

-- BEGIN oeis-a223734.R1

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

-- BEGIN oeis-a224030.R1

-- Reduction oeis-a224030.R1 of A224030: 0 < k < n with 2n + k and 2n^3 + k^3 both prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a224030: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 217`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 217`. This is the open conjecture.
-/

namespace OMA.R_oeis_a224030_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 217 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → 217 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3)
end OMA.R_oeis_a224030_R1
-- STEP oeis-a224030.R1.H1
example : OMA.R_oeis_a224030_R1.H1 := by
  unfold OMA.R_oeis_a224030_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a224030.R1.H1
-- END oeis-a224030.R1

-- BEGIN oeis-a224274.R1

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

-- BEGIN oeis-a224487.R1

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

-- BEGIN oeis-a227864.R1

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

-- BEGIN oeis-a227898.R1

-- Reduction oeis-a227898.R1 of A227898: Number of primes p < n with p + 6 and n + (n - p)^2 both prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a227898: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 906`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 906`. This is the open conjecture.
-/

namespace OMA.R_oeis_a227898_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 906 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 906 < n →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
end OMA.R_oeis_a227898_R1
-- STEP oeis-a227898.R1.H1
example : OMA.R_oeis_a227898_R1.H1 := by
  unfold OMA.R_oeis_a227898_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a227898.R1.H1
-- END oeis-a227898.R1

-- BEGIN oeis-a227899.R1

-- Reduction oeis-a227899.R1 of A227899: Number of primes p < n with 3*p - 4 and n^2 + (n - p)^2 both prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a227899: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 754`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 754`. This is the open conjecture.
-/

namespace OMA.R_oeis_a227899_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 754 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧
      (n ^ 2 + (n - p) ^ 2).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 754 < n →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧
      (n ^ 2 + (n - p) ^ 2).Prime
end OMA.R_oeis_a227899_R1
-- STEP oeis-a227899.R1.H1
example : OMA.R_oeis_a227899_R1.H1 := by
  unfold OMA.R_oeis_a227899_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a227899.R1.H1
-- END oeis-a227899.R1

-- BEGIN oeis-a227908.R1

-- Reduction oeis-a227908.R1 of A227908: Number of ways to write 2*n = p + q with p, q and (p-1)^2 + q^2 all prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a227908: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 643`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 643`. This is the open conjecture.
-/

namespace OMA.R_oeis_a227908_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 16, 292} : Finset ℕ) → n ≤ 643 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 16, 292} : Finset ℕ) → 643 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime
end OMA.R_oeis_a227908_R1
-- STEP oeis-a227908.R1.H1
example : OMA.R_oeis_a227908_R1.H1 := by
  unfold OMA.R_oeis_a227908_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a227908.R1.H1
-- END oeis-a227908.R1

-- BEGIN oeis-a227909.R1

-- Reduction oeis-a227909.R1 of A227909: 2n = p + q with p, q and (p-1)*(q+1) - 1 all prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a227909: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1001`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1001`. This is the open conjecture.
-/

namespace OMA.R_oeis_a227909_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 1001 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
        Nat.Prime ((p - 1) * (q + 1) - 1)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 1001 < n →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
        Nat.Prime ((p - 1) * (q + 1) - 1)
end OMA.R_oeis_a227909_R1
-- STEP oeis-a227909.R1.H1
example : OMA.R_oeis_a227909_R1.H1 := by
  unfold OMA.R_oeis_a227909_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a227909.R1.H1
-- END oeis-a227909.R1

-- BEGIN oeis-a228431.R1

-- Reduction oeis-a228431.R1 of A228431: Number of ordered ways to write n = x + y (x, y > 0) with p(3, x) + p(6, y) prime, where p(3, k) denotes the triangular number k*(k+1)/2 and p(6, k) denotes the hexagonal number k*(2*k-1) = p(3, 2*k-1).
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a228431: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 764`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 764`. This is the open conjecture.
-/

namespace OMA.R_oeis_a228431_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 764 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
        (x * (x + 1) / 2 + y * (2 * y - 1)).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 764 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
        (x * (x + 1) / 2 + y * (2 * y - 1)).Prime
end OMA.R_oeis_a228431_R1
-- STEP oeis-a228431.R1.H1
example : OMA.R_oeis_a228431_R1.H1 := by
  unfold OMA.R_oeis_a228431_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a228431.R1.H1
-- END oeis-a228431.R1

-- BEGIN oeis-a228456.R1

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

-- BEGIN oeis-a228574.R1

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

-- BEGIN oeis-a228947.R1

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

-- BEGIN oeis-a229974.R1

-- Reduction oeis-a229974.R1 of A229974: Number of ways to write n = x + y + z (x, y, z > 0) with the six numbers 2*x-1, 2*x+1, 2*x*y-1, 2*x*y+1, 2*x*y*z-1, 2*x*y*z+1 all prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a229974: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 810`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 810`. This is the open conjecture.
-/

namespace OMA.R_oeis_a229974_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 810 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x - 1).Prime ∧ (2 * x + 1).Prime ∧ (2 * x * y - 1).Prime ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 810 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x - 1).Prime ∧ (2 * x + 1).Prime ∧ (2 * x * y - 1).Prime ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
end OMA.R_oeis_a229974_R1
-- STEP oeis-a229974.R1.H1
example : OMA.R_oeis_a229974_R1.H1 := by
  unfold OMA.R_oeis_a229974_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a229974.R1.H1
-- END oeis-a229974.R1

-- BEGIN oeis-a230037.R1

-- Reduction oeis-a230037.R1 of A230037: Number of ways to write n = x + y + z (0 < x <= y <= z) such that the four pairs {6*x-1, 6*x+1}, {6*y-1, 6*y+1}, {6*z-1, 6*z+1} and {6*x*y-1, 6*x*y+1} are twin prime pairs.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230037: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1002`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1002`. This is the open conjecture.
-/

namespace OMA.R_oeis_a230037_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 1002 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → 1002 < n →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
end OMA.R_oeis_a230037_R1
-- STEP oeis-a230037.R1.H1
example : OMA.R_oeis_a230037_R1.H1 := by
  unfold OMA.R_oeis_a230037_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a230037.R1.H1
-- END oeis-a230037.R1

-- BEGIN oeis-a230194.R1

-- Reduction oeis-a230194.R1 of A230194: Number of ways to write n = x + y + z (x, y, z > 0) such that all the 11 integers 6*x-1, 6*x+1, 6*x-5, 6*x+5, 6*y-1, 6*y-5, 6*y+5, 6*(x+y)+5, 6*z-1, 6*z-5 and 6*z+5 are prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230194: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1005`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1005`. This is the open conjecture.
-/

namespace OMA.R_oeis_a230194_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 1005 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧ (6 * x + 5).Prime ∧
      (6 * y - 1).Prime ∧ (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧ (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧ (6 * z + 5).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 1005 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧ (6 * x + 5).Prime ∧
      (6 * y - 1).Prime ∧ (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧ (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧ (6 * z + 5).Prime
end OMA.R_oeis_a230194_R1
-- STEP oeis-a230194.R1.H1
example : OMA.R_oeis_a230194_R1.H1 := by
  unfold OMA.R_oeis_a230194_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a230194.R1.H1
-- END oeis-a230194.R1

-- BEGIN oeis-a230230.R1

-- Reduction oeis-a230230.R1 of A230230: 2n = p + q with p, q, 3p - 10, 3q + 10 all prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230230: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1003`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1003`. This is the open conjecture.
-/

namespace OMA.R_oeis_a230230_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 1003 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧
        Nat.Prime (3 * q + 10)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 1003 < n →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧
        Nat.Prime (3 * q + 10)
end OMA.R_oeis_a230230_R1
-- STEP oeis-a230230.R1.H1
example : OMA.R_oeis_a230230_R1.H1 := by
  unfold OMA.R_oeis_a230230_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a230230.R1.H1
-- END oeis-a230230.R1

-- BEGIN oeis-a230243.R1

-- Reduction oeis-a230243.R1 of A230243: Number of primes p < n with 3*p + 8 and (p-1)*n + 1 both prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230243: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1004`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1004`. This is the open conjecture.
-/

namespace OMA.R_oeis_a230243_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 1004 →
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (3 * p + 8).Prime ∧ ((p - 1) * n + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → 1004 < n →
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (3 * p + 8).Prime ∧ ((p - 1) * n + 1).Prime
end OMA.R_oeis_a230243_R1
-- STEP oeis-a230243.R1.H1
example : OMA.R_oeis_a230243_R1.H1 := by
  unfold OMA.R_oeis_a230243_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a230243.R1.H1
-- END oeis-a230243.R1

-- BEGIN oeis-a230252.R1

-- Reduction oeis-a230252.R1 of A230252: Number of ways to write n = x + y (x, y > 0) with 2*x + 1, x^2 + x + 1 and y^2 + y + 1 all prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230252: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 890`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 890`. This is the open conjecture.
-/

namespace OMA.R_oeis_a230252_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 890 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 890 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime
end OMA.R_oeis_a230252_R1
-- STEP oeis-a230252.R1.H1
example : OMA.R_oeis_a230252_R1.H1 := by
  unfold OMA.R_oeis_a230252_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a230252.R1.H1
-- END oeis-a230252.R1

-- BEGIN oeis-a230261.R1

-- Reduction oeis-a230261.R1 of A230261: Number of ways to write 2*n - 1 = p + q with p, p + 6 and q^4 + 1 all prime, where q is a positive integer.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230261: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 73`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 73`. This is the open conjecture.
-/

namespace OMA.R_oeis_a230261_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 73 →
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧
      p + q = 2 * n - 1

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 73 < n →
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧
      p + q = 2 * n - 1
end OMA.R_oeis_a230261_R1
-- STEP oeis-a230261.R1.H1
example : OMA.R_oeis_a230261_R1.H1 := by
  unfold OMA.R_oeis_a230261_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a230261.R1.H1
-- END oeis-a230261.R1

-- BEGIN oeis-a230351.R1

-- Reduction oeis-a230351.R1 of A230351: Number of ordered ways to write n = p + q (q > 0) with p, 2*p^2 - 1 and 2*q^2 - 1 all prime
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230351: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 750`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 750`. This is the open conjecture.
-/

namespace OMA.R_oeis_a230351_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 750 →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧
    p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧ (2 * q ^ 2 - 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 750 < n →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧
    p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧ (2 * q ^ 2 - 1).Prime
end OMA.R_oeis_a230351_R1
-- STEP oeis-a230351.R1.H1
example : OMA.R_oeis_a230351_R1.H1 := by
  unfold OMA.R_oeis_a230351_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a230351.R1.H1
-- END oeis-a230351.R1

-- BEGIN oeis-a230546.R1

-- Reduction oeis-a230546.R1 of A230546: Least positive integer k <= n such that 2*k^2-1 is a prime and n - k is a square, or 0 if such an integer k does not exist.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230546: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1001`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1001`. This is the open conjecture.
-/

namespace OMA.R_oeis_a230546_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 1001 →
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (2 * k ^ 2 - 1).Prime ∧ IsSquare (n - k)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 1001 < n →
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (2 * k ^ 2 - 1).Prime ∧ IsSquare (n - k)
end OMA.R_oeis_a230546_R1
-- STEP oeis-a230546.R1.H1
example : OMA.R_oeis_a230546_R1.H1 := by
  unfold OMA.R_oeis_a230546_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a230546.R1.H1
-- END oeis-a230546.R1

-- BEGIN oeis-a231168.R1

-- Reduction oeis-a231168.R1 of A231168: Number of ways to write n = x + y + z (x, y, z > 0) such that x^2 + y^2 + z^2 + z is a square, and 6*x + 1, 6*y - 1, 6*z -1 are all prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a231168: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1005`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1005`. This is the open conjecture.
-/

namespace OMA.R_oeis_a231168_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 1005 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x + y + z ∧
        IsSquare (x ^ 2 + y ^ 2 + z ^ 2 + z) ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧
        (6 * z - 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 1005 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x + y + z ∧
        IsSquare (x ^ 2 + y ^ 2 + z ^ 2 + z) ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧
        (6 * z - 1).Prime
end OMA.R_oeis_a231168_R1
-- STEP oeis-a231168.R1.H1
example : OMA.R_oeis_a231168_R1.H1 := by
  unfold OMA.R_oeis_a231168_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a231168.R1.H1
-- END oeis-a231168.R1
