import Mathlib
import FormalConjectures.OEIS.«232194»
import FormalConjectures.OEIS.«2326»
import FormalConjectures.OEIS.«233566»
import FormalConjectures.OEIS.«233864»
import FormalConjectures.OEIS.«234246»
import FormalConjectures.OEIS.«234694»
import FormalConjectures.OEIS.«234809»
import FormalConjectures.OEIS.«236097»
import FormalConjectures.OEIS.«236511»
set_option maxHeartbeats 40000

-- BEGIN OeisA232194.conjecture_1.R1
section

/-!
# OeisA232194.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 120, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 120.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA232194_conjecture_1_R1

/-- The finite range n ≤ 120. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 2 → n ≤ 120 → OeisA232194.a n > 0

/-- The open part: n > 120. -/
def H2 : Prop :=
  ∀ n : ℕ, 120 < n → OeisA232194.a n > 0
end OMA.R_OeisA232194_conjecture_1_R1
end
-- STEP OeisA232194.conjecture_1.R1.H1
example : OMA.R_OeisA232194_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA232194_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA232194.conjecture_1.R1.H1
-- END OeisA232194.conjecture_1.R1

-- BEGIN OeisA232194.conjecture_2.R1
section

/-!
# A232194: the five indices with `a n = 1` and the open direction

`a n` counts the `0 < x < n` with `n x + (n - x)` and `n (n - x) - x` both prime.
The conjecture `a n = 1 ↔ n ∈ {3, 4, 6, 20, 24}` says that exactly those five indices
admit a unique such decomposition.

`H1` is the finite direction: at `3`, `4`, `6`, `20` and `24` the count is one.  This is a
direct computation of `a` on the five values.

`H2` is the open direction: no other index has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA232194_conjecture_2_R1

/-- The finite direction: the five listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({3, 4, 6, 20, 24} : Finset ℕ) → OeisA232194.a n = 1

/-- The open direction: count one happens only at the five listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, OeisA232194.a n = 1 → n ∈ ({3, 4, 6, 20, 24} : Finset ℕ)
end OMA.R_OeisA232194_conjecture_2_R1
end
-- STEP OeisA232194.conjecture_2.R1.H1
example : OMA.R_OeisA232194_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA232194_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA232194.conjecture_2.R1.H1
-- END OeisA232194.conjecture_2.R1

-- BEGIN OeisA2326.conjecture2.R1
section

/-!
Reduction of OEIS A002326 `conjecture2`: for every odd prime `p` and every `k ≥ 2`,
`ord_{p^(k+1)}(2) = p * ord_{p^k}(2)`, where `a n` is the order of `2` modulo `2n + 1`.

Write `v` for the exponent of `p` in `2 ^ (p - 1) - 1` (so `v ≥ 1` by Fermat, and `v ≥ 2` exactly
for Wieferich primes). Lifting the exponent gives `ord_{p^(k+1)}(2) = p * ord_{p^k}(2)` for every
`k ≥ v`. The statement therefore splits by whether `p` is a Wieferich prime:

* `H1` (non-Wieferich primes, `v = 1`): the order identity holds for every `k ≥ 1`;
* `H2` (Wieferich primes): no prime has `p ^ 3 ∣ 2 ^ (p - 1) - 1`, that is `v = 2` for every
  Wieferich prime. This is the open part; `main` derives the identity for `k ≥ 2` from it.

Credit: @ivillar
-/

namespace OMA.R_OeisA2326_conjecture2_R1

/-- Non-Wieferich primes: if `p` is an odd prime with `p ^ 2 ∤ 2 ^ (p - 1) - 1`, then the order of
`2` modulo `p ^ (k + 1)` is `p` times its order modulo `p ^ k`, for every `k ≥ 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    ∀ k : ℕ, 1 ≤ k → orderOf (2 : ZMod (p ^ (k + 1))) = p * orderOf (2 : ZMod (p ^ k))

/-- Wieferich primes: a prime `p` with `p ^ 2 ∣ 2 ^ (p - 1) - 1` never has
`p ^ 3 ∣ 2 ^ (p - 1) - 1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ p ^ 3 ∣ 2 ^ (p - 1) - 1

/-- `2 ^ n = 1` in `ZMod N` exactly when `N` divides `2 ^ n - 1`. -/
lemma two_pow_eq_one_iff (N n : ℕ) : (2 : ZMod N) ^ n = 1 ↔ N ∣ 2 ^ n - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  exact sub_eq_zero.symm

/-- The order of `2` modulo `N` divides `n` exactly when `N` divides `2 ^ n - 1`. -/
lemma orderOf_two_dvd_iff (N n : ℕ) : orderOf (2 : ZMod N) ∣ n ↔ N ∣ 2 ^ n - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, two_pow_eq_one_iff]

lemma two_pow_sub_one_ne_zero {n : ℕ} (hn : n ≠ 0) : 2 ^ n - 1 ≠ 0 := by
  have := Nat.one_lt_two_pow hn
  omega

lemma not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n : ℕ) : ¬ p ∣ 2 ^ n := by
  intro h
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h
  have h3 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  subst h3
  exact absurd hodd (by decide)

/-- Lifting the exponent for `2 ^ n - 1` at an odd prime `p` dividing it. -/
lemma val_two_pow_mul {p : ℕ} [Fact p.Prime] (hodd : Odd p) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hdvd : p ∣ 2 ^ n - 1) :
    padicValNat p (2 ^ (n * m) - 1) = padicValNat p (2 ^ n - 1) + padicValNat p m := by
  have h := padicValNat.pow_sub_pow hodd (Nat.one_lt_two_pow hn) hdvd
    (not_dvd_two_pow Fact.out hodd n) hm
  rwa [one_pow, ← pow_mul] at h

/-- Fermat's little theorem for the base `2`. -/
lemma dvd_two_pow_pred_sub_one {p : ℕ} [Fact p.Prime] (hodd : Odd p) : p ∣ 2 ^ (p - 1) - 1 := by
  rw [← two_pow_eq_one_iff]
  apply ZMod.pow_card_sub_one_eq_one
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact not_dvd_two_pow Fact.out hodd 1 (by simpa using h2)

/-- Order lifting in abstract form: if `d` and `D` are the orders of `2` modulo `p ^ k` and
`p ^ (k + 1)`, and `k` is at least the exponent of `p` in `2 ^ (p - 1) - 1`, then `D = p * d`. -/
lemma lift_core {p : ℕ} [Fact p.Prime] (hodd : Odd p) {k d D : ℕ}
    (hk : padicValNat p (2 ^ (p - 1) - 1) ≤ k)
    (hd : ∀ n : ℕ, d ∣ n ↔ p ^ k ∣ 2 ^ n - 1)
    (hD : ∀ n : ℕ, D ∣ n ↔ p ^ (k + 1) ∣ 2 ^ n - 1) : D = p * d := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hferm : p ∣ 2 ^ (p - 1) - 1 := dvd_two_pow_pred_sub_one hodd
  have hv1 : 1 ≤ padicValNat p (2 ^ (p - 1) - 1) :=
    one_le_padicValNat_of_dvd (two_pow_sub_one_ne_zero hp1) hferm
  have hppow : p ^ (k - padicValNat p (2 ^ (p - 1) - 1)) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hn0 : (p - 1) * p ^ (k - padicValNat p (2 ^ (p - 1) - 1)) ≠ 0 := Nat.mul_ne_zero hp1 hppow
  -- the exponent `(p - 1) * p ^ (k - v)` has valuation exactly `k`
  have hVn : padicValNat p (2 ^ ((p - 1) * p ^ (k - padicValNat p (2 ^ (p - 1) - 1))) - 1) = k := by
    rw [val_two_pow_mul hodd hp1 hppow hferm, padicValNat.prime_pow]
    omega
  have hdn : d ∣ (p - 1) * p ^ (k - padicValNat p (2 ^ (p - 1) - 1)) := by
    rw [hd, padicValNat_dvd_iff_le (two_pow_sub_one_ne_zero hn0), hVn]
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn0 (Nat.eq_zero_of_zero_dvd hdn)
  have hpk : p ^ k ∣ 2 ^ d - 1 := (hd d).mp dvd_rfl
  have hpd : p ∣ 2 ^ d - 1 := dvd_trans (dvd_pow_self p (by omega)) hpk
  have hVd_ge : k ≤ padicValNat p (2 ^ d - 1) :=
    (padicValNat_dvd_iff_le (two_pow_sub_one_ne_zero hd0)).mp hpk
  -- the valuation at the order `d` is exactly `k`
  have hVd : padicValNat p (2 ^ d - 1) = k := by
    obtain ⟨m, hm⟩ := hdn
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hn0 (by simpa using hm)
    have h := val_two_pow_mul hodd hd0 hm0 hpd
    rw [← hm, hVn] at h
    omega
  have hdp0 : d * p ≠ 0 := Nat.mul_ne_zero hd0 hp.ne_zero
  have hDdp : D ∣ d * p := by
    rw [hD, padicValNat_dvd_iff_le (two_pow_sub_one_ne_zero hdp0),
      val_two_pow_mul hodd hd0 hp.ne_zero hpd, hVd, padicValNat_self]
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hdp0 (Nat.eq_zero_of_zero_dvd hDdp)
  have hpkD : p ^ (k + 1) ∣ 2 ^ D - 1 := (hD D).mp dvd_rfl
  have hdD : d ∣ D := by
    rw [hd]
    exact dvd_trans (pow_dvd_pow p (Nat.le_succ k)) hpkD
  obtain ⟨m, hm⟩ := hdD
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hD0 (by simpa using hm)
  have hVD : k + 1 ≤ padicValNat p (2 ^ D - 1) :=
    (padicValNat_dvd_iff_le (two_pow_sub_one_ne_zero hD0)).mp hpkD
  have hval := val_two_pow_mul hodd hd0 hm0 hpd
  rw [← hm, hVd] at hval
  have hpm : p ∣ m := dvd_of_one_le_padicValNat (by omega)
  have hdpD : d * p ∣ D := by
    rw [hm]
    exact Nat.mul_dvd_mul_left d hpm
  rw [mul_comm p d]
  exact Nat.dvd_antisymm hDdp hdpD

/-- Order lifting for the order of `2` modulo powers of an odd prime. -/
theorem orderOf_two_lift {p : ℕ} [Fact p.Prime] (hodd : Odd p) {k : ℕ}
    (hk : padicValNat p (2 ^ (p - 1) - 1) ≤ k) :
    orderOf (2 : ZMod (p ^ (k + 1))) = p * orderOf (2 : ZMod (p ^ k)) :=
  lift_core hodd hk (orderOf_two_dvd_iff _) (orderOf_two_dvd_iff _)

/-- For odd `p`, the term `a ((p ^ j - 1) / 2)` is the order of `2` modulo `p ^ j`. -/
lemma a_eq_orderOf {p : ℕ} (hodd : Odd p) (j : ℕ) :
    OeisA2326.a ((p ^ j - 1) / 2) = orderOf (2 : ZMod (p ^ j)) := by
  have h : 2 * ((p ^ j - 1) / 2) + 1 = p ^ j := by
    obtain ⟨t, ht⟩ := hodd.pow (n := j)
    omega
  unfold OeisA2326.a
  rw [h]
end OMA.R_OeisA2326_conjecture2_R1
end
-- STEP OeisA2326.conjecture2.R1.H1
example : OMA.R_OeisA2326_conjecture2_R1.H1 := by
  unfold OMA.R_OeisA2326_conjecture2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA2326.conjecture2.R1.H1
-- END OeisA2326.conjecture2.R1

-- BEGIN OeisA2326.conjecture2.R2
section

-- Reduction OeisA2326.conjecture2.R2 of Multiplicative order of 2 mod 2n+1 — conjecture2
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Orders of 2 modulo consecutive powers of an odd prime: the tested grid and the open tail

The theorem says that for every `k ≥ 2` and every odd prime `p`,

  ord of 2 modulo `p ^ (k + 1)` equals `p` times ord of 2 modulo `p ^ k`,

written in the file as `a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2)`, with `a n` the order
of `2` modulo `2 * n + 1`. The OEIS comment on A002326 (Ahmad J. Masad, Oct 17 2020) records exactly
how far this has been tested: there is no counterexample for `k` and `p` both up to 1000.

So the grid of pairs `(k, p)` splits into the tested square and its complement:

* `H1` (tested range): every `k` with `2 ≤ k ≤ 1000` and every odd prime `p ≤ 1000`. This is the
  finite verification reported in the OEIS entry. It is one identity per pair, with both sides
  orders of `2` modulo explicit numbers, so each pair is a finite computation.
* `H2` (the rest): `1000 < k` or `1000 < p`. Nothing here is known. The docstring of the problem
  shows that this tail is in fact equivalent to the `k = 2` case (`conjecture1`) by lifting the
  exponent at `p`, so `H2` is the open core of the problem.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split.
-/

namespace OMA.R_OeisA2326_conjecture2_R2

/-- The tested square: `2 ≤ k ≤ 1000` and odd primes `p ≤ 1000`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 1000 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 1000 →
    OeisA2326.a ((p ^ (k + 1) - 1) / 2) = p * OeisA2326.a ((p ^ k - 1) / 2)

/-- The open tail: `1000 < k` or `1000 < p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ p : ℕ, p.Prime → p ≠ 2 → (1000 < k ∨ 1000 < p) →
    OeisA2326.a ((p ^ (k + 1) - 1) / 2) = p * OeisA2326.a ((p ^ k - 1) / 2)
end OMA.R_OeisA2326_conjecture2_R2
end
-- STEP OeisA2326.conjecture2.R2.H1
example : OMA.R_OeisA2326_conjecture2_R2.H1 := by
  unfold OMA.R_OeisA2326_conjecture2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA2326.conjecture2.R2.H1
-- END OeisA2326.conjecture2.R2

-- BEGIN OeisA233566.conjecture_1.R1
section

-- Reduction OeisA233566.conjecture_1.R1 of the count of primes p < n with p * phi(n - p) - 1 prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `p * phi(n - p) - 1` prime: the tabulated range and the open tail

`a n` counts the primes `p < n` for which `p * phi (n - p) - 1` is also prime, with `phi` Euler's
totient. Sun's conjecture (i) is `a n > 0` for every `n > 3`: every `n > 3` has a prime `p < n`
whose product with the totient of the remaining part, minus one, is prime again.

For a fixed `n` the count is a finite sum over the primes `p < n`, so every single `n` is decided
by computation; what is open is a uniform argument, and no argument is known for a product of a
prime with a totient.

The OEIS entry A233566 carries Sun's table of `a(n)` for `n = 1..10000`, and that table has
`a(n) > 0` for every `n > 3` in it. Beyond a finite search there is no proof, so the conjecture
splits at the end of the tabulated range:

* `H1` (tabulated range): `3 < n <= 10000` has `a n > 0`. Finite: for each `n` at most `pi n`
  products `p * phi (n - p) - 1` below `n ^ 2`.
* `H2` (the open tail): `10000 < n` has `a n > 0`. Nothing is known here: it contains the
  infinitude of primes of this shape, which is open.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, with no
upstream lemma, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA233566_conjecture_1_R1

/-- The tabulated range: every `n` with `3 < n <= 10000` has a prime `p < n` with
`p * phi (n - p) - 1` prime (OEIS A233566: Sun's table of `a(n)` for `n = 1..10000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 10000 → 0 < OeisA233566.a n

/-- The open tail: every `n > 10000` has such a prime `p < n`. Nothing is known here, so no
argument is available for it. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → 0 < OeisA233566.a n
end OMA.R_OeisA233566_conjecture_1_R1
end
-- STEP OeisA233566.conjecture_1.R1.H1
example : OMA.R_OeisA233566_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA233566_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA233566.conjecture_1.R1.H1
-- END OeisA233566.conjecture_1.R1

-- BEGIN OeisA233864.conjecture_1.R1
section

/-!
# OeisA233864.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 150, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 150.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA233864_conjecture_1_R1

/-- The finite range n ≤ 150. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 150 → 0 < OeisA233864.a n

/-- The open part: n > 150. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → 0 < OeisA233864.a n
end OMA.R_OeisA233864_conjecture_1_R1
end
-- STEP OeisA233864.conjecture_1.R1.H1
example : OMA.R_OeisA233864_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA233864_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA233864.conjecture_1.R1.H1
-- END OeisA233864.conjecture_1.R1

-- BEGIN OeisA234246.conjecture_1.R1
section

/-!
Sun's conjecture that k phi(n - k) + 1 is a square for some 0 < k < n when n
does not divide 6. Classical slice from the identity
(c^2 f + 2c) f + 1 = (c f + 1)^2 and (c^2 f - 2c) f + 1 = (c f - 1)^2 with
f = phi(j): taking n - k = j shows a(n) > 0 for every n of the form
j + c^2 phi(j) + 2c or j + c^2 phi(j) - 2c (j, c at least 1, the second
when positive). This infinite family covers about 95 percent of n up to
20000; H2 is the remaining n (33, 41, 45, 53, 76, ...), still open.
-/

namespace OMA.R_OeisA234246_conjecture_1_R1

def H1 : Prop := ∀ j c : ℕ, 0 < j → 0 < c →
    0 < OeisA234246.a (j + (c ^ 2 * j.totient + 2 * c)) ∧
    (2 * c < c ^ 2 * j.totient → 0 < OeisA234246.a (j + (c ^ 2 * j.totient - 2 * c)))

def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ n ∣ 6 →
    (∀ j c : ℕ, 0 < j → 0 < c → n ≠ j + (c ^ 2 * j.totient + 2 * c) ∧
      (2 * c < c ^ 2 * j.totient → n ≠ j + (c ^ 2 * j.totient - 2 * c))) →
    0 < OeisA234246.a n
end OMA.R_OeisA234246_conjecture_1_R1
end
-- STEP OeisA234246.conjecture_1.R1.H1
example : OMA.R_OeisA234246_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA234246_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA234246.conjecture_1.R1.H1
-- END OeisA234246.conjecture_1.R1

-- BEGIN OeisA234246.conjecture_2.R1
section

/-!
# A234246: the nine indices with `a n = 1` and the open direction

The conjecture `a n = 1 ↔ n ∈ {4, 5, 8, 9, 12, 13, 24, 33, 49}` says that the count of
`0 < k < n` with `k * φ(n - k) + 1` a square equals one exactly at those nine indices.

`H1` is the finite direction: at each of the nine indices the count is one.  This is a direct
computation of totients and squares over the finitely many `k < n`.

`H2` is the open direction: no other index has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA234246_conjecture_2_R1

/-- The finite direction: the nine listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) → OeisA234246.a n = 1

/-- The open direction: count one happens only at the nine listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, OeisA234246.a n = 1 → n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ)
end OMA.R_OeisA234246_conjecture_2_R1
end
-- STEP OeisA234246.conjecture_2.R1.H1
example : OMA.R_OeisA234246_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA234246_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA234246.conjecture_2.R1.H1
-- END OeisA234246.conjecture_2.R1

-- BEGIN OeisA234694.conjecture_1.R1
section

/-!
# OeisA234694.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 60, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 60.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA234694_conjecture_1_R1

/-- The finite range n ≤ 60. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 60 → 0 < OeisA234694.a n

/-- The open part: n > 60. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → 0 < OeisA234694.a n
end OMA.R_OeisA234694_conjecture_1_R1
end
-- STEP OeisA234694.conjecture_1.R1.H1
example : OMA.R_OeisA234694_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA234694_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA234694.conjecture_1.R1.H1
-- END OeisA234694.conjecture_1.R1

-- BEGIN OeisA234809.conjecture.R1
section

-- Reduction OeisA234809.conjecture of Number of integers $0 < k < n$ such that $p = k + \phi(n - k)$ and $2(n - p) + 1$ is prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `k + phi (n - k)`

Conjecture in A234809: `a(n) > 0` for every `n > 2`, where `a(n)` counts the `0 < k < n` with
`p = k + phi (n - k)` prime and `2 * (n - p) + 1` prime (`Nat.totient` is `phi`).

For a fixed `n` this is a finite search over `k = 1 .. n - 1`: one totient table up to `n` and two
exact primality tests per candidate, both numbers being below `2 * n`.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so `p = k + phi (n - k)` and the second condition `2 * (n - p) + 1` are
read as the entry means them. Then I ran the search over every `n = 3 .. 4000`: `a(n) > 0` for every
`n` there. Small `n` have few representations (`a(3) = 1`, from `k = 1`, `p = 1 + phi 2 = 2`,
`2 * (3 - 2) + 1 = 3`), and a typical witness further out is `n = 4000`, `k = 19`:
`phi 3981 = 2652`, `p = 2671` is prime and `2 * (4000 - 2671) + 1 = 2659` is prime.

What stays open is uniformity in `n`. `phi (n - k)` jumps with the factorisation of `n - k`, so
`k + phi (n - k)` is not a polynomial in `n` and not even a linear function of `n - k`; the second
condition then asks about `2 * (n - p) + 1`, which is again a totient-dependent number. No theorem
produces a prime of this shape for every `n`; even the case `k = 1`, which asks for `1 + phi (n - 1)`
prime, is open.

* `H1` (checked range): `a(n) > 0` for every `n` with `2 < n <= 4000`. Finite: an exhaustive scan of
  `k = 1 .. n - 1` for every such `n`, with one totient table and two exact primality tests per
  candidate.
* `H2` (the open tail): `a(n) > 0` for every `n > 4000`. This is the whole difficulty: `phi` has no
  algebraic description, so the prime values of `k + phi (n - k)` and of `2 * (n - k - phi (n - k)) + 1`
  cannot be produced uniformly in `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA234809_conjecture_R1

/-- The checked range: `a(n) > 0` for every `n` with `2 < n <= 4000` (exhaustive scan of
`k = 1 .. n - 1` for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 4000 → 0 < OeisA234809.a n

/-- The open tail: `a(n) > 0` for every `n > 4000`. Nothing is known here: `phi (n - k)` depends on
the factorisation of `n - k`, so neither `k + phi (n - k)` nor `2 * (n - k - phi (n - k)) + 1` is a
form whose prime values a theorem can supply for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → 0 < OeisA234809.a n
end OMA.R_OeisA234809_conjecture_R1
end
-- STEP OeisA234809.conjecture.R1.H1
example : OMA.R_OeisA234809_conjecture_R1.H1 := by
  unfold OMA.R_OeisA234809_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA234809.conjecture.R1.H1
-- END OeisA234809.conjecture.R1

-- BEGIN OeisA236097.conjecture.R1
section

-- Reduction OeisA236097.conjecture.R1 of the count of k with p = phi(k) + phi(n - k) / 2 + 1
-- and prime(p) - p -+ 1 twin primes
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Totients followed by a twin prime of primes: the tabulated range and the open tail

`a n` counts the integers `0 < k < n - 2` for which `p = phi k + phi (n - k) / 2 + 1` is prime and
`p_p - p - 1`, `p_p - p + 1` are both prime, where `p_p` is the `p`-th prime. Sun's conjecture is
`a n > 0` for every `n > 31`: every such `n` has a `k` whose totients produce a prime index `p`
with a twin prime pair just below the `p`-th prime, which would give infinitely many primes `p`
with `{p_p - p - 1, p_p - p + 1}` a twin prime pair.

For a fixed `n` the count is a finite sum over `k < n - 1`, so every single `n` is decided by
computation; what is open is a uniform argument, and no argument is known for the twin prime shape
it forces.

The OEIS entry A236097 carries Sun's table of `a(n)` for `n = 1..10000`, and that table has
`a(n) > 0` for every `n > 31` in it. Beyond a finite search there is no proof, so the conjecture
splits at the end of the tabulated range:

* `H1` (tabulated range): `31 < n <= 10000` has `a n > 0`. Finite: for each `n` at most `n - 3`
  totient sums and primality tests of numbers below `n log n`.
* `H2` (the open tail): `10000 < n` has `a n > 0`. Nothing is known here: it contains the
  infinitude of twin prime pairs `(p_p - p - 1, p_p - p + 1)`, which is open.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, with no
upstream lemma, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA236097_conjecture_R1

/-- The tabulated range: every `n` with `31 < n <= 10000` has a witness `k < n - 2` with
`p = phi k + phi (n - k) / 2 + 1` prime and `p_p - p -+ 1` a twin prime pair
(OEIS A236097: Sun's table of `a(n)` for `n = 1..10000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 31 < n → n ≤ 10000 → 0 < OeisA236097.a n

/-- The open tail: every `n > 10000` has such a witness. This range contains the (open) statement
that there are infinitely many primes `p` with `p_p - p - 1` and `p_p - p + 1` both prime, so no
argument is known for it. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → 0 < OeisA236097.a n
end OMA.R_OeisA236097_conjecture_R1
end
-- STEP OeisA236097.conjecture.R1.H1
example : OMA.R_OeisA236097_conjecture_R1.H1 := by
  unfold OMA.R_OeisA236097_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA236097.conjecture.R1.H1
-- END OeisA236097.conjecture.R1

-- BEGIN OeisA236511.conjecture.R1
section

-- Reduction OeisA236511.conjecture.R1 of Prime quadruplets generated by $p = 3\phi(k) + \phi(n-k) - 1$
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Prime quadruplets from `3 phi(k) + phi(n - k) - 1`: the searched range and the open tail

`a n` counts the integers `0 < k < n` for which
`p = 3 * phi k + phi (n - k) - 1` makes `p`, `p + 2`, `p + 6`, `p + 8` all prime, that is, a prime
quadruplet `(p, p + 2, p + 6, p + 8)`. Sun's conjecture is that `a n > 0` for every `n > 1075`.

For a fixed `n` the count is a finite search over `k < n`, so every single `n` is decided by
computation; what is open is a uniform argument. As the entry says, the conjecture implies that
there are infinitely many prime quadruplets, so no known argument reaches it.

The OEIS entry A236511 records exactly how far the computation was pushed: `a(n) > 0` for all
`n > 1075` was verified for `n` up to `50000` (Zhi-Wei Sun; the entry carries a table of `a(n)` for
`n = 1..10000`). Beyond a finite search there is no proof. So the conjecture splits at the end of
the verified range:

* `H1` (searched range): `1075 < n <= 50000` has `a n > 0`. Finite: for each `n` at most `n - 1`
  quadruplet tests of numbers below `3 * 50000`.
* `H2` (the open tail): `50000 < n` has `a n > 0`. Nothing is known here: it contains the
  infinitude of prime quadruplets, which is open.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, with no
upstream lemma, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA236511_conjecture_R1

/-- The searched range: every `n` with `1075 < n <= 50000` has a witness `k < n` for which
`p = 3 * phi k + phi (n - k) - 1` gives the prime quadruplet `p, p + 2, p + 6, p + 8`
(OEIS A236511: the conjecture `a(n) > 0` for `n > 1075` was verified for `n` up to `50000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1075 < n → n ≤ 50000 → 0 < OeisA236511.a n

/-- The open tail: every `n > 50000` has such a witness. This range contains the (open) statement
that there are infinitely many prime quadruplets, so no argument is known for it. -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → 0 < OeisA236511.a n
end OMA.R_OeisA236511_conjecture_R1
end
-- STEP OeisA236511.conjecture.R1.H1
example : OMA.R_OeisA236511_conjecture_R1.H1 := by
  unfold OMA.R_OeisA236511_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA236511.conjecture.R1.H1
-- END OeisA236511.conjecture.R1
