import Mathlib
import FormalConjectures.OEIS.«130911»
import FormalConjectures.OEIS.«135508»
import FormalConjectures.OEIS.«153330»
import FormalConjectures.OEIS.«1599»
import FormalConjectures.OEIS.«160324»
import FormalConjectures.OEIS.«1818»
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option maxHeartbeats 40000

-- BEGIN OeisA130911.conjecture.R1
section

-- Reduction OeisA130911.conjecture of Shevelev's non-negativity conjecture for the prime popcount walk
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for the walk `sum signWeight (p_i)`

Conjecture in A130911 (Shevelev): `a(n) >= 0` for every `n > 3`, where
`a(n) = sum_{i < n} signWeight (p_i)`, `p_i` is the `i`-th prime and `signWeight (k) = +1` if the
binary digit sum of `k` is odd, `-1` if it is even.

For fixed `n` this is finite: `a(n)` is the cumulative sum of a fixed `±1` sequence along the
primes, so one sieve of the primes up to `p_n` gives every value at once.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the parity reading of `signWeight` is the entry's. Then I ran the
walk over every `n = 4 .. 1000000`: `a(n) >= 0` throughout (it returns to `0` at `n = 4` and
`n = 10`, and `a(10^6) = 32458`). The walk has drifted far positive, but that is an empirical fact
of the first million primes.

What stays open is uniformity in `n`. `signWeight (p)` is the parity of the binary digit sum of a
prime, a `±1`-valued function of `p` with no arithmetic description, and the primes supply no
mixing property that would keep the partial sums from eventually dipping below `0`; a negative
excursion arbitrarily far out is consistent with everything known about the sequence.

* `H1` (checked range): `a(n) >= 0` for every `n` with `3 < n <= 1000000`. Finite: the first
  `10^6` primes from one sieve (up to `15485863`), then the cumulative sum of `signWeight`.
* `H2` (the open tail): `a(n) >= 0` for every `n > 1000000`. This is the whole difficulty: an
  unbounded-in-principle `±1` walk driven by the binary digit sums of the primes, with no theorem
  preventing a later negative partial sum.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA130911_conjecture_R1

/-- The checked range: `a(n) >= 0` for every `n` with `3 < n <= 1000000` (the cumulative sum of
`signWeight` over the first `10^6` primes). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 1000000 → OeisA130911.a n ≥ 0

/-- The open tail: `a(n) >= 0` for every `n > 1000000`. Nothing is known here: a `±1` walk with
steps given by the parity of the binary digit sum of the primes, with no mixing property available
to prevent a negative partial sum arbitrarily far out. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → OeisA130911.a n ≥ 0
end OMA.R_OeisA130911_conjecture_R1
end
-- STEP OeisA130911.conjecture.R1.H1
example : OMA.R_OeisA130911_conjecture_R1.H1 := by
  unfold OMA.R_OeisA130911_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA130911.conjecture.R1.H1
-- END OeisA130911.conjecture.R1

-- BEGIN OeisA135508.conjecture.R1
section

-- Conditional reduction by @harshshah1618.
-- The case p = 2 modulo 3 is discharged using H1.
-- H2 isolates the remaining coprimality obstruction; it is unproved.
namespace OMA.R_OeisA135508_conjecture_R1
open OeisA135508

lemma x_pos (n : ℕ) (hn : 1 ≤ n) : 0 < x n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih =>
      change 0 < 2 * x (n + 1) + Nat.lcm (x (n + 1)) (n + 2)
      omega

lemma x_succ_fact (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = x n * (2 + (n + 1) / Nat.gcd (x n) (n + 1)) := by
  cases n with
  | zero => omega
  | succ k =>
    change 2 * x (k + 1) + Nat.lcm (x (k + 1)) (k + 2) = _
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
    ring

lemma a_eq_div_gcd (n : ℕ) (hn : 1 ≤ n) :
    a n = (n + 1) / Nat.gcd (x n) (n + 1) := by
  rw [a, if_neg (by omega), x_succ_fact n hn]
  simp [x_pos n hn]

lemma a_le (n : ℕ) (hn : 1 ≤ n) : a n ≤ n + 1 := by
  rw [a_eq_div_gcd n hn]
  exact Nat.div_le_self _ _

lemma x_dvd_succ (n : ℕ) (hn : 1 ≤ n) : x n ∣ x (n + 1) := by
  rw [x_succ_fact n hn]
  exact Nat.dvd_mul_right _ _

lemma prime_not_dvd_x_before {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n)
    (hsmall : n + 2 < p) : ¬ p ∣ x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · omega
    · simp [x, hp.not_dvd_one]
    · rw [x_succ_fact (k + 1) (by omega)]
      intro hd
      rcases hp.dvd_mul.mp hd with hleft | hright
      · exact ih (k + 1) (by omega) (by omega) (by omega) hleft
      · have hpos : 0 < (2 + (k + 2) / Nat.gcd (x (k + 1)) (k + 2) : ℕ) := by positivity
        have hle := Nat.div_le_self (k + 2) (Nat.gcd (x (k + 1)) (k + 2))
        exact Nat.not_dvd_of_pos_of_lt hpos (by omega) hright

lemma a_at_prime (p : ℕ) (hp : p.Prime) :
    a (p - 1) = if p ∣ x (p - 1) then 1 else p := by
  rw [a_eq_div_gcd _ (by have := hp.two_le; omega), Nat.sub_add_cancel hp.one_le]
  split_ifs with hd
  · rw [Nat.gcd_eq_right hd, Nat.div_self hp.pos]
  · have hc : Nat.Coprime (x (p - 1)) p := (hp.coprime_iff_not_dvd.mpr hd).symm
    rw [hc.gcd_eq_one, Nat.div_one]

lemma a_dvd (n : ℕ) (hn : 1 ≤ n) : a n ∣ n + 1 := by
  rw [a_eq_div_gcd n hn]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

lemma x_succ_mul_a (n : ℕ) (hn : 1 ≤ n) : x (n + 1) = x n * (a n + 2) := by
  rw [x_succ_fact n hn, a_eq_div_gcd n hn, Nat.add_comm 2]

lemma prime_dvd_x_at_next {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ x (p - 1) ↔ p ∣ x (p - 2) := by
  have he : p - 1 = (p - 2) + 1 := by omega
  rw [he, x_succ_mul_a _ (by omega), hp.dvd_mul]
  constructor
  · rintro (h | h)
    · exact h
    · have hb := a_le (p - 2) (by omega)
      have ha := a_dvd (p - 2) (by omega)
      have hupper : a (p - 2) + 2 < 2 * p := by omega
      have heq : a (p - 2) + 2 = p := by
        obtain ⟨k, hk⟩ := h
        have hkpos : 0 < k := by nlinarith
        have hkone : k = 1 := by nlinarith
        simpa only [hkone, Nat.mul_one] using hk
      have hane : a (p - 2) = p - 2 := by omega
      rw [hane] at ha
      have hh : p - 2 ∣ 1 := by
        have ha' : p - 2 ∣ (p - 2) + 1 := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using ha
        exact (Nat.dvd_add_iff_right (dvd_refl (p - 2))).mpr ha'
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hh
      omega
  · exact Or.inl

lemma prime_dvd_x_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ x (p - 1) ↔ a (p - 3) = p - 2 := by
  rw [prime_dvd_x_at_next hp hp5]
  have he : p - 2 = (p - 3) + 1 := by omega
  rw [he, x_succ_mul_a _ (by omega), hp.dvd_mul]
  have hpre := prime_not_dvd_x_before hp (p - 3) (by omega) (by omega)
  rw [or_iff_right hpre]
  constructor
  · intro hd
    have hb := a_le (p - 3) (by omega)
    have hl := Nat.le_of_dvd (by omega : 0 < a (p - 3) + 2) hd
    omega
  · intro ha
    have heq : a (p - 3) + 2 = p := by omega
    rw [heq]

lemma prime_target_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    a (p - 1) = p ↔ a (p - 3) ≠ p - 2 := by
  constructor
  · intro ha heq
    have hd := (prime_dvd_x_iff hp hp5).mpr heq
    rw [a_at_prime p hp, if_pos hd] at ha
    omega
  · intro heq
    have hd : ¬ p ∣ x (p - 1) := fun hd => heq ((prime_dvd_x_iff hp hp5).mp hd)
    rw [a_at_prime p hp, if_neg hd]

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → 3 ∣ x n

def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 →
  ¬ (p - 2).Prime → ¬ Nat.Coprime (x (p - 3)) (p - 2)

lemma prime_mod_three_two (hthree : H1) {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) (h5 : p ≠ 5) :
    a (p - 1) = p := by
  by_cases hp7 : 7 ≤ p
  · rw [prime_target_iff hp (by omega)]
    intro ha
    have hd := hthree (p - 3) (by omega)
    have hm : 3 ∣ (p - 3) + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hg : 3 ∣ Nat.gcd (x (p - 3)) ((p - 3) + 1) := Nat.dvd_gcd hd hm
    have hmul : a (p - 3) * Nat.gcd (x (p - 3)) ((p - 3) + 1) = (p - 3) + 1 := by
      rw [a_eq_div_gcd _ (by omega)]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hgpos := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hg
    have hrel : p - 2 = (p - 3) + 1 := by omega
    rw [ha, hrel] at hmul
    have hb := Nat.mul_le_mul_left ((p - 3) + 1) hgpos
    rw [hmul] at hb
    omega
  · have h : p = 2 ∨ p = 5 := by
      have hp2 := hp.two_le
      omega
    rcases h with rfl | rfl
    · decide
    · exact False.elim (h5 rfl)
end OMA.R_OeisA135508_conjecture_R1
end
-- STEP OeisA135508.conjecture.R1.H1
example : OMA.R_OeisA135508_conjecture_R1.H1 := by
  unfold OMA.R_OeisA135508_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA135508.conjecture.R1.H1
-- END OeisA135508.conjecture.R1

-- BEGIN OeisA135508.conjecture.R1.H2.R1
section

namespace OMA.R_OeisA135508_conjecture_R1_H2_R1

open OeisA135508
open OMA.R_OeisA135508_conjecture_R1

/-- A finite table of primes r where the multiplier r+2 introduces q before its square. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 1000000 →
    ∃ r : ℕ, r.Prime ∧ 5 < r ∧ r < q^2 ∧ r % 3 = 2 ∧ q ∣ r + 2

/-- For the remaining candidates, any prime factor of p-2 and any timely witness suffice. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    1000000 < (p - 2).minFac →
    ∃ q : ℕ, q.Prime ∧ q ∣ p - 2 ∧
      ∃ r : ℕ, r.Prime ∧ 5 < r ∧ r < p - 2 ∧ r % 3 = 2 ∧ q ∣ r + 2

lemma three_persists : OMA.R_OeisA135508_conjecture_R1.H1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih => exact ih.trans (x_dvd_succ k (by omega))

lemma divides_later {q m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hd : q ∣ x m) :
    q ∣ x n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hd
  | succ k hk ih => exact ih.trans (x_dvd_succ k (by omega))

lemma witness_divides_later {q r n : ℕ} (hr : r.Prime) (h5 : 5 < r)
    (hmod : r % 3 = 2) (hdiv : q ∣ r + 2) (hrn : r ≤ n) : q ∣ x n := by
  have ha := prime_mod_three_two three_persists hr hmod (by omega)
  have hxr := x_succ_mul_a (r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega, ha] at hxr
  apply divides_later (m := r) (by omega) hrn
  rw [hxr]
  exact dvd_mul_of_dvd_right hdiv _
end OMA.R_OeisA135508_conjecture_R1_H2_R1
end
-- STEP OeisA135508.conjecture.R1.H2.R1.H1
example : OMA.R_OeisA135508_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA135508_conjecture_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA135508.conjecture.R1.H2.R1.H1
-- END OeisA135508.conjecture.R1.H2.R1

-- ANC R OeisA135508.conjecture.R1.H2.R2
section

/-!
# Divisors at composite indices in McEachen's recurrence

harshshah1618's reduction R1 supplies the recurrence multiplier and prime-input
criterion. MattGaiser's R2 uses persistence of divisibility. MacChan1203
observed the square multiplier in note 145944. diregoblin gave the full
prime-square case and a restriction on composite indices for close semiprimes
in note 113360. Here any earlier d supported on the prime factors of p−2
can be used. Hennyrick's prime-index witness (PR 1354) introduces a divisor
through a known value a(t−1) = t at a prime t > 5 congruent to 2 modulo 3.
The transfer below accepts any such sequence value. For the least factor
480059903, Hennyrick's earlier test also applies at the prime 5280658931.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2

open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (a_eq_div_gcd prime_target_iff x_dvd_succ x_succ_fact)

private theorem x_dvd_later {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : x m ∣ x n := by
  induction n, hmn using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n h ih => exact ih.trans (x_dvd_succ n (by omega))

/-- A prime shared with N persists to every term from index d onward. -/
theorem common_factor_by {N d n : ℕ} (hd : 2 ≤ d) (by_index : d ≤ n)
    (support : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ N)
    (shift : 1 < Nat.gcd (d + 2) N) : ¬ Nat.Coprime (x n) N := by
  have prior : 1 ≤ d - 1 := by omega
  by_cases clear : Nat.Coprime (x (d - 1)) d
  · have step := x_succ_fact (d - 1) prior
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d), clear.gcd_eq_one, Nat.div_one,
      Nat.add_comm 2 d] at step
    have enters : d + 2 ∣ x d := by rw [step]; exact dvd_mul_left _ _
    exact Nat.not_coprime_of_dvd_of_dvd shift
      (((Nat.gcd_dvd_left _ _).trans enters).trans (x_dvd_later (by omega) by_index))
      (Nat.gcd_dvd_right _ _)
  · obtain ⟨q, hq, hx, hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp clear
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      (hx.trans (x_dvd_later prior (by omega))) (support q hq hqd)

/-- The prime-input criterion written in terms of the running product at p−3. -/
theorem value_of_noncoprime {p : ℕ} (hp : p.Prime) (five : 5 ≤ p)
    (common : ¬ Nat.Coprime (x (p - 3)) (p - 2)) : a (p - 1) = p := by
  change Nat.gcd (x (p - 3)) (p - 2) ≠ 1 at common
  have positive := Nat.gcd_pos_of_pos_right (x (p - 3)) (show 0 < p - 2 by omega)
  apply (prime_target_iff hp five).2
  rw [a_eq_div_gcd _ (by omega), show p - 3 + 1 = p - 2 by omega]
  exact ne_of_lt (Nat.div_lt_self (by omega) (by omega))

/-- McEachen's original sequence value from an index strictly before p−2. -/
theorem value_of_index {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (before : d < p - 2)
    (support : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2)
    (shift : 1 < Nat.gcd (d + 2) (p - 2)) : a (p - 1) = p :=
  value_of_noncoprime hp (by omega) (common_factor_by hd (by omega) support shift)

/-- A proper divisor of p−2 automatically meets the prime-support condition. -/
theorem value_of_divisor {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (before : d < p - 2)
    (divides : d ∣ p - 2) (shift : 1 < Nat.gcd (d + 2) (p - 2)) :
    a (p - 1) = p :=
  value_of_index hp hd before (fun _ _ h => h.trans divides) shift

/-- A concrete composite index is 85, with gcd(85+2,2465)=29. -/
theorem small_value : a 2466 = 2467 :=
  value_of_divisor (p := 2467) (d := 85) (by norm_num1) (by decide)
    (by decide) (by decide) (by decide)

/-- Mathlib's Lucas test with the complete prime factorization of the predecessor. -/
private theorem lucas_of_list {p : ℕ} (g : ZMod p) (factors : List ℕ)
    (product : p - 1 = factors.prod) (primes : ∀ f ∈ factors, f.Prime)
    (full : g ^ (p - 1) = 1) (parts : ∀ f ∈ factors, g ^ ((p - 1) / f) ≠ 1) : p.Prime := by
  apply lucas_primality p g full
  intro q hq divides
  rw [product] at divides
  obtain ⟨f, mem, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp divides
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f mem)).mp hd
  exact parts _ mem

theorem large_prime : Nat.Prime 1715357508890911939 := by
  apply lucas_of_list (7 : ZMod 1715357508890911939)
    [2, 3, 3, 3, 3, 13, 23, 1867, 15307, 1239179] (by decide)
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · reduce_mod_char
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

/-- Here d = 1000199 * 1714651 and gcd(d+2,p−2) = 1000213. -/
theorem large_value : a 1715357508890911938 = 1715357508890911939 :=
  value_of_divisor (p := 1715357508890911939) (d := 1000199 * 1714651)
    large_prime (by decide) (by decide) (by decide) (by decide)

/-- Every divisor of t+2 divides x(n) for all n ≥ t once a(t−1) = t is known. -/
theorem dvd_x_of_value {q t n : ℕ} (ht : 2 ≤ t) (later : t ≤ n)
    (value : a (t - 1) = t) (factor : q ∣ t + 2) : q ∣ x n := by
  have step := OMA.R_OeisA135508_conjecture_R1.x_succ_mul_a (t - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), value] at step
  have enters : q ∣ x t := by rw [step]; exact dvd_mul_of_dvd_right factor _
  exact enters.trans (x_dvd_later (by omega) later)

/-- A composite N other than a product of two primes is at least its least factor cubed.
This is the size comparison in MattGaiser's cubic-introduction reduction (PR 8354). -/
theorem minFac_cube_le_of_not_semiprime {N : ℕ} (two : 2 ≤ N) (composite : ¬ N.Prime)
    (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ N = u * v) : N.minFac ^ 3 ≤ N := by
  let q := N.minFac
  let r := N / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have prod : q * r = N := Nat.mul_div_cancel' (Nat.minFac_dvd N)
  have square : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) composite
  have hqr : q ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ hq.pos
    simpa only [← pow_two, prod] using square
  have hr : 2 ≤ r := hq.two_le.trans hqr
  have composite_r : ¬ r.Prime := fun prime => not_two ⟨q, r, hq, prime, prod.symm⟩
  have r_dvd : r ∣ N := by rw [← prod]; exact dvd_mul_left _ _
  have least : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
    ((Nat.minFac_dvd r).trans r_dvd)
  have bound : q ^ 2 ≤ r := (Nat.pow_le_pow_left least 2).trans
    (Nat.minFac_sq_le_self (by omega) composite_r)
  calc
    q ^ 3 = q * q ^ 2 := by ring
    _ ≤ q * r := Nat.mul_le_mul_left q bound
    _ = N := prod

/-- A sequence value strictly before the cube gives a common factor at index N−1. -/
theorem common_factor_of_value_before_cube {N t : ℕ} (two : 2 ≤ N) (composite : ¬ N.Prime)
    (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ N = u * v)
    (ht : 2 ≤ t) (early : t < N.minFac ^ 3) (value : a (t - 1) = t)
    (factor : N.minFac ∣ t + 2) : ¬ Nat.Coprime (x (N - 1)) N := by
  have cube := minFac_cube_le_of_not_semiprime two composite not_two
  exact Nat.not_coprime_of_dvd_of_dvd (Nat.minFac_prime (by omega : N ≠ 1)).one_lt
    (dvd_x_of_value ht (by omega) value factor) (Nat.minFac_dvd N)

/-- Transfer a verified term below the least prime factor's cube to McEachen's value at p−1. -/
theorem value_of_term_before_cube {p t : ℕ} (hp : p.Prime) (five : 5 ≤ p)
    (composite : ¬ (p - 2).Prime) (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v)
    (ht : 2 ≤ t) (early : t < (p - 2).minFac ^ 3) (value : a (t - 1) = t)
    (factor : (p - 2).minFac ∣ t + 2) : a (p - 1) = p := by
  apply value_of_noncoprime hp five
  simpa only [Nat.sub_sub] using
    common_factor_of_value_before_cube (by omega : 2 ≤ p - 2) composite not_two ht early value factor

/-- The fixed least factor divides the shift of the previously verified large value. -/
theorem common_factor_minFac_480059903 {N : ℕ} (two : 2 ≤ N) (composite : ¬ N.Prime)
    (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ N = u * v)
    (least : N.minFac = 480059903) : ¬ Nat.Coprime (x (N - 1)) N := by
  apply common_factor_of_value_before_cube (t := 1715357508890911939) two composite not_two
    (by decide) _ large_value
  · rw [least]; decide
  · rw [least]; decide

/-- McEachen's value throughout the H2 family with least prime factor 480059903. -/
theorem value_minFac_480059903 {p : ℕ} (hp : p.Prime) (five : 5 ≤ p)
    (composite : ¬ (p - 2).Prime)
    (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v)
    (least : (p - 2).minFac = 480059903) : a (p - 1) = p := by
  apply value_of_noncoprime hp five
  simpa only [Nat.sub_sub] using
    common_factor_minFac_480059903 (by omega : 2 ≤ p - 2) composite not_two least

/-- Remaining semiprime predecessors when no qualifying index occurs. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) → ¬ Nat.Coprime (x (p - 3)) (p - 2)

/-- Remaining predecessors with at least three prime factors counted with multiplicity
and least prime factor different from 480059903. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) → (p - 2).minFac ≠ 480059903 →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) → ¬ Nat.Coprime (x (p - 3)) (p - 2)
end OMA.R_OeisA135508_conjecture_R1_H2_R2
end

-- BEGIN OeisA135508.conjecture.R1.H2.R2.H1.R1
section

/-!
# McEachen's conjecture for primes congruent to 2 modulo 480059903

Hennyrick's prime-index witness (PR 1354) supplies the factor 480059903 at
the prime 5280658931. The divisibility persists by harshshah1618's recurrence
identity. Following diregoblin's fixed-factor argument (desk note 113360),
it suffices to cover the cofactors before that index. Here the common divisor
of 210 and each cofactor from 2 through 10 covers that entire interval.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R1

open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (prime_mod_three_two x_dvd_succ)
open OMA.R_OeisA135508_conjecture_R1_H2_R2 (dvd_x_of_value value_of_noncoprime)

private theorem persists {d m n : ℕ} (hm : 1 ≤ m) (later : m ≤ n) (hd : d ∣ x m) :
    d ∣ x n := by
  induction n, later using Nat.le_induction with
  | base => exact hd
  | succ n hn ih => exact ih.trans (x_dvd_succ n (by omega))

private theorem prime_witness {r q : ℕ} (hr : r.Prime) (hr5 : 5 < r)
    (residue : r % 3 = 2) (factor : q ∣ r + 2) : q ∣ x r := by
  have three : OMA.R_OeisA135508_conjecture_R1.H1 :=
    fun n hn => persists (m := 4) (by decide) hn (by decide)
  exact dvd_x_of_value (by omega) (le_refl r) (prime_mod_three_two three hr residue (by omega)) factor

private theorem small_factors : 210 ∣ x 47 := by
  have thirty : 30 ∣ x 47 := persists (m := 4) (by decide) (by decide) (by decide)
  have seven : 7 ∣ x 47 := prime_witness (by decide) (by decide) (by decide) (by decide)
  exact (by decide : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd thirty seven

/-- A proper divisor present by index 11q−2 suffices for every cofactor. -/
theorem common_factor_of_early_divisor {N q : ℕ} (large : 47 ≤ q) (proper : q < N)
    (divides : q ∣ N) (early : q ∣ x (11 * q - 2)) : ¬ Nat.Coprime (x (N - 1)) N := by
  obtain ⟨k, hk⟩ := divides
  have two : 2 ≤ k := by
    by_contra! small
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp_all
  by_cases later : 11 ≤ k
  · have bound : 11 * q ≤ N := calc
      11 * q ≤ k * q := Nat.mul_le_mul_right q later
      _ = N := by rw [hk, Nat.mul_comm]
    exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < q)
      (persists (m := 11 * q - 2) (by omega) (by omega) early) ⟨k, hk⟩
  · have hit : 1 < Nat.gcd 210 k := by
      have ten : k ≤ 10 := by omega
      interval_cases k <;> decide
    have stock : 210 ∣ x (N - 1) := persists (m := 47) (by decide) (by omega) small_factors
    have cofactor : k ∣ N := hk ▸ dvd_mul_left k q
    exact Nat.not_coprime_of_dvd_of_dvd hit ((Nat.gcd_dvd_left _ _).trans stock)
      ((Nat.gcd_dvd_right _ _).trans cofactor)

private theorem witness_prime : Nat.Prime 5280658931 := by
  let g : ZMod 5280658931 := 2
  let factors : List ℕ := [2, 5, 1831, 288403]
  have product : 5280658931 - 1 = factors.prod := by decide
  have primes : ∀ f ∈ factors, f.Prime := by
    intro f mem
    simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> norm_num1
  apply lucas_primality 5280658931 g (by dsimp [g]; reduce_mod_char)
  intro q hq divides
  rw [product] at divides
  obtain ⟨f, mem, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp divides
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f mem)).mp hd
  simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> dsimp [g] <;> reduce_mod_char <;> decide

/-- Hennyrick's prime-index criterion at r = 11 · 480059903 − 2. -/
theorem factor_at_witness : 480059903 ∣ x (11 * 480059903 - 2) :=
  prime_witness (r := 5280658931) witness_prime (by decide) (by decide) (by decide)

/-- The full prime progression in the original sequence, including its first prime 2. -/
theorem prime_progression (p : ℕ) (hp : p.Prime) (residue : p % 480059903 = 2) :
    a (p - 1) = p := by
  by_cases first : p = 2
  · subst p
    exact OeisA135508.a_1
  have next : p ≠ 480059905 := by
    rintro rfl
    exact (by norm_num1 : ¬ Nat.Prime 480059905) hp
  have repr : 2 + 480059903 * (p / 480059903) = p := by
    simpa only [residue] using Nat.mod_add_div p 480059903
  have divides : 480059903 ∣ p - 2 := ⟨p / 480059903, by omega⟩
  apply value_of_noncoprime hp (by omega)
  simpa only [Nat.sub_sub] using common_factor_of_early_divisor
    (by decide) (by omega) divides factor_at_witness

/-- The early-divisor case, proved by the finite cofactor argument above. -/
def H1 : Prop :=
  ∀ N q : ℕ, 47 ≤ q → q < N → q ∣ N → q ∣ x (11 * q - 2) → ¬ Nat.Coprime (x (N - 1)) N

/-- Semiprimes still requiring a common factor after both index tests. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) →
    (¬ ∃ q : ℕ, 47 ≤ q ∧ q < p - 2 ∧ q ∣ p - 2 ∧ q ∣ x (11 * q - 2)) →
    ¬ Nat.Coprime (x (p - 3)) (p - 2)

theorem early_divisors : H1 := fun _ _ large proper divides early =>
  common_factor_of_early_divisor large proper divides early
end OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R1
end
-- STEP OeisA135508.conjecture.R1.H2.R2.H1.R1.H1
example : OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R1.H1 := by
  unfold OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA135508.conjecture.R1.H2.R2.H1.R1.H1
-- END OeisA135508.conjecture.R1.H2.R2.H1.R1

-- ANC R OeisA135508.conjecture.R2
section

/-!
Cubic introduction and a balanced semiprime residual.

For m=p-2, let q be its least prime factor and r=m/q. Cubic introduction
handles r>=q^2. If r<q^2, then r is prime, since every prime factor of r
is at least q. The second hypothesis covers this remaining semiprime range.
An odd prime cannot first enter x at a multiple of itself, so stock at x(m)
already occurs in x(m-1). The hypotheses remain open.
-/

namespace OMA.R_OeisA135508_conjecture_R2

open OeisA135508

lemma x_pos (n : ℕ) (hn : 1 ≤ n) : 0 < x n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih =>
      change 0 < 2 * x (n + 1) + Nat.lcm (x (n + 1)) (n + 2)
      omega

lemma x_succ_fact (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = x n * (2 + (n + 1) / Nat.gcd (x n) (n + 1)) := by
  cases n with
  | zero => omega
  | succ k =>
    change 2 * x (k + 1) + Nat.lcm (x (k + 1)) (k + 2) = _
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
    ring

lemma a_eq_div_gcd (n : ℕ) (hn : 1 ≤ n) :
    a n = (n + 1) / Nat.gcd (x n) (n + 1) := by
  rw [a, if_neg (by omega), x_succ_fact n hn]
  simp [x_pos n hn]

lemma a_le (n : ℕ) (hn : 1 ≤ n) : a n ≤ n + 1 := by
  rw [a_eq_div_gcd n hn]
  exact Nat.div_le_self _ _

lemma x_dvd_succ (n : ℕ) (hn : 1 ≤ n) : x n ∣ x (n + 1) := by
  rw [x_succ_fact n hn]
  exact Nat.dvd_mul_right _ _

lemma prime_not_dvd_x_before {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n)
    (hsmall : n + 2 < p) : ¬ p ∣ x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · omega
    · simp [x, hp.not_dvd_one]
    · rw [x_succ_fact (k + 1) (by omega)]
      intro hd
      rcases hp.dvd_mul.mp hd with hleft | hright
      · exact ih (k + 1) (by omega) (by omega) (by omega) hleft
      · have hpos : 0 < (2 + (k + 2) / Nat.gcd (x (k + 1)) (k + 2) : ℕ) := by positivity
        have hle := Nat.div_le_self (k + 2) (Nat.gcd (x (k + 1)) (k + 2))
        exact Nat.not_dvd_of_pos_of_lt hpos (by omega) hright

lemma a_at_prime (p : ℕ) (hp : p.Prime) :
    a (p - 1) = if p ∣ x (p - 1) then 1 else p := by
  rw [a_eq_div_gcd _ (by have := hp.two_le; omega), Nat.sub_add_cancel hp.one_le]
  split_ifs with hd
  · rw [Nat.gcd_eq_right hd, Nat.div_self hp.pos]
  · have hc : Nat.Coprime (x (p - 1)) p := (hp.coprime_iff_not_dvd.mpr hd).symm
    rw [hc.gcd_eq_one, Nat.div_one]

lemma a_dvd (n : ℕ) (hn : 1 ≤ n) : a n ∣ n + 1 := by
  rw [a_eq_div_gcd n hn]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

lemma x_succ_mul_a (n : ℕ) (hn : 1 ≤ n) : x (n + 1) = x n * (a n + 2) := by
  rw [x_succ_fact n hn, a_eq_div_gcd n hn, Nat.add_comm 2]

lemma prime_dvd_x_at_next {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ x (p - 1) ↔ p ∣ x (p - 2) := by
  have he : p - 1 = (p - 2) + 1 := by omega
  rw [he, x_succ_mul_a _ (by omega), hp.dvd_mul]
  constructor
  · rintro (h | h)
    · exact h
    · have hb := a_le (p - 2) (by omega)
      have ha := a_dvd (p - 2) (by omega)
      have hupper : a (p - 2) + 2 < 2 * p := by omega
      have heq : a (p - 2) + 2 = p := by
        obtain ⟨k, hk⟩ := h
        have hkpos : 0 < k := by nlinarith
        have hkone : k = 1 := by nlinarith
        simpa only [hkone, Nat.mul_one] using hk
      have hane : a (p - 2) = p - 2 := by omega
      rw [hane] at ha
      have hh : p - 2 ∣ 1 := by
        have ha' : p - 2 ∣ (p - 2) + 1 := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using ha
        exact (Nat.dvd_add_iff_right (dvd_refl (p - 2))).mpr ha'
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hh
      omega
  · exact Or.inl

lemma prime_dvd_x_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ x (p - 1) ↔ a (p - 3) = p - 2 := by
  rw [prime_dvd_x_at_next hp hp5]
  have he : p - 2 = (p - 3) + 1 := by omega
  rw [he, x_succ_mul_a _ (by omega), hp.dvd_mul]
  have hpre := prime_not_dvd_x_before hp (p - 3) (by omega) (by omega)
  rw [or_iff_right hpre]
  constructor
  · intro hd
    have hb := a_le (p - 3) (by omega)
    have hl := Nat.le_of_dvd (by omega : 0 < a (p - 3) + 2) hd
    omega
  · intro ha
    have heq : a (p - 3) + 2 = p := by omega
    rw [heq]

lemma prime_target_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    a (p - 1) = p ↔ a (p - 3) ≠ p - 2 := by
  constructor
  · intro ha heq
    have hd := (prime_dvd_x_iff hp hp5).mpr heq
    rw [a_at_prime p hp, if_pos hd] at ha
    omega
  · intro heq
    have hd : ¬ p ∣ x (p - 1) := fun hd => heq ((prime_dvd_x_iff hp hp5).mp hd)
    rw [a_at_prime p hp, if_neg hd]

lemma divides_later {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hd : d ∣ x m) :
    d ∣ x n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hd
  | succ k hk ih => exact ih.trans (x_dvd_succ k (by omega))

lemma target_of_noncoprime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hnot : ¬ Nat.Coprime (x (p - 3)) (p - 2)) : a (p - 1) = p := by
  rw [prime_target_iff hp h5]
  intro ha
  apply hnot
  have hmul : a (p - 3) * Nat.gcd (x (p - 3)) ((p - 3) + 1) = (p - 3) + 1 := by
    rw [a_eq_div_gcd _ (by omega)]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he : (p - 3) + 1 = p - 2 := by omega
  rw [he, ha] at hmul
  change Nat.gcd (x (p - 3)) (p - 2) = 1
  nlinarith [Nat.zero_le (Nat.gcd (x (p - 3)) (p - 2))]

lemma absent_persists_at_multiple {q n : ℕ} (hq : q.Prime) (hodd : 2 < q)
    (hn : 1 ≤ n) (hqn : q ∣ n + 1) (habsent : ¬ q ∣ x n) :
    ¬ q ∣ x (n + 1) := by
  rw [x_succ_mul_a n hn]
  intro hd
  rcases hq.dvd_mul.mp hd with hx | hm
  · exact habsent hx
  · have hprod : a n * Nat.gcd (x n) (n + 1) = n + 1 := by
      rw [a_eq_div_gcd n hn]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hdiv : q ∣ a n * Nat.gcd (x n) (n + 1) := by rwa [hprod]
    have hqa : q ∣ a n := by
      rcases hq.dvd_mul.mp hdiv with ha | hg
      · exact ha
      · exact False.elim (habsent (hg.trans (Nat.gcd_dvd_left _ _)))
    have htwo : q ∣ 2 := (Nat.dvd_add_iff_right hqa).mpr hm
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) htwo
    omega

lemma prime_dvd_before_multiple {d m : ℕ} (hd : d.Prime) (hd2 : 2 < d)
    (hm : 2 ≤ m) (hdm : d ∣ m) (hdx : d ∣ x m) : d ∣ x (m-1) := by
  by_contra habsent
  have hdiv : d ∣ m-1+1 := by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hdm
  have hh := absent_persists_at_multiple hd hd2 (by omega : 1 ≤ m-1) hdiv habsent
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hh
  exact hh hdx

/-- Every prime at least 5 is introduced by its cube. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ x (q^3)

/-- A balanced semiprime preceding a prime has one of its factors in the stock. -/
def H2 : Prop := ∀ q r : ℕ, q.Prime → r.Prime → 5 ≤ q → q ≤ r → r < q^2 →
  (q*r+2).Prime → q ∣ x (q*r) ∨ r ∣ x (q*r)
end OMA.R_OeisA135508_conjecture_R2
end

-- BEGIN OeisA135508.conjecture.R2.H1.R1
section

namespace OMA.R_OeisA135508_conjecture_R2_H1_R1

open OeisA135508 OMA.R_OeisA135508_conjecture_R2

/-- This finite premise is exactly the conclusion of the certificate merged in PR 1800. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 1000000 →
    ∃ r : ℕ, r.Prime ∧ 5 < r ∧ r < q^2 ∧ r % 3 = 2 ∧ q ∣ r+2

/-- At large primes, the auxiliary factor of r-2 can vary with the witness. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 1000000 < q →
    ∃ r d : ℕ, r.Prime ∧ r ≤ q^3 ∧ q ∣ r+2 ∧
      d.Prime ∧ 3 ≤ d ∧ d ∣ r-2 ∧ d^3 ≤ r-2

lemma witness_of_factor {q r n d : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hd1 : 1 < d) (hx : d ∣ x (r - 3)) (hf : d ∣ r - 2)
    (hd : q ∣ r + 2) (hbound : r ≤ n) : q ∣ x n := by
  have ha : a (r - 1) = r := by
    apply target_of_noncoprime hr (by omega)
    intro hc
    have h := (Nat.dvd_gcd hx hf)
    rw [hc.gcd_eq_one] at h
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hd1) h
  apply divides_later (m := r) (by omega) hbound
  have hrec := x_succ_mul_a (r - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r), ha] at hrec
  rw [hrec]
  exact hd.trans (dvd_mul_left _ _)
end OMA.R_OeisA135508_conjecture_R2_H1_R1
end
-- STEP OeisA135508.conjecture.R2.H1.R1.H1
example : OMA.R_OeisA135508_conjecture_R2_H1_R1.H1 := by
  unfold OMA.R_OeisA135508_conjecture_R2_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA135508.conjecture.R2.H1.R1.H1
-- END OeisA135508.conjecture.R2.H1.R1

-- BEGIN OeisA135508.conjecture.R2.H2.R1
section

/-!
# The square-divisor case of McEachen's prime recurrence

MattGaiser's reduction R2 supplies the balanced-semiprime step and its
recurrence and persistence lemmas. MacChan1203 observed in root desk note
145944 that when q is absent just before q², the multiplier is q²+2.

If r divides q²+2, that multiplier supplies r. Thus q or r divides every
term from q² onward. For primes 5 ≤ q ≤ r with p−2 = qr this gives
McEachen's original equality at p−1 when p is prime. The proof below
discharges H1. The remaining H2 has r ∤ q²+2.
-/

-- uses note #145944

namespace OeisA135508.SquareIndex

open OMA.R_OeisA135508_conjecture_R2 (x_succ_fact divides_later target_of_noncoprime)

/-- At the square of a prime, the term is divisible by the prime or by its square plus two. -/
theorem at_square {q : ℕ} (hq : q.Prime) :
    q ∣ x (q^2) ∨ q^2 + 2 ∣ x (q^2) := by
  have hsq : 2 ≤ q^2 := (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left hq.two_le 2)
  by_cases present : q ∣ x (q^2 - 1)
  · exact Or.inl (divides_later (by omega : 1 ≤ q^2 - 1) (Nat.sub_le _ _) present)
  · right
    have cop : Nat.Coprime (x (q^2 - 1)) (q^2) := hq.coprime_pow_of_not_dvd present
    have step := x_succ_fact (q^2 - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q^2), cop.gcd_eq_one, Nat.div_one,
      Nat.add_comm 2 (q^2)] at step
    rw [step]
    exact dvd_mul_left _ _

/-- Any divisor of q²+2 gives the same alternative at every index from q² onwards. -/
theorem factor_by {q r n : ℕ} (hq : q.Prime) (square : r ∣ q^2 + 2) (bound : q^2 ≤ n) :
    q ∣ x n ∨ r ∣ x n := by
  have positive : 1 ≤ q^2 := pow_pos hq.pos 2
  obtain left | right := at_square hq
  · exact Or.inl (divides_later positive bound left)
  · exact Or.inr (divides_later positive bound (square.trans right))

/-- In the original sequence a, a prime p with the indicated factorization occurs at p−1. -/
theorem mceachen_of_factorization {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h5 : 5 ≤ q) (order : q ≤ r) (factor : p - 2 = q*r) (square : r ∣ q^2 + 2) :
    a (p - 1) = p := by
  have different : q ≠ r := by
    rintro rfl
    have htwo : q ∣ 2 := (Nat.dvd_add_iff_right (dvd_pow_self q (by decide : 2 ≠ 0))).mpr square
    have := Nat.le_of_dvd (by decide : 0 < 2) htwo
    omega
  have before : q^2 < q*r := by
    simpa only [pow_two] using Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne order different) hq.pos
  have qle : q ≤ q*r := by simpa using Nat.mul_le_mul_left q hr.one_le
  apply target_of_noncoprime hp (by omega)
  rw [show p - 3 = q*r - 1 by omega, factor]
  obtain left | right := factor_by hq square (show q^2 ≤ q*r - 1 by omega)
  · exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt left (dvd_mul_right q r)
  · exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt right (dvd_mul_left r q)

end OeisA135508.SquareIndex

namespace OMA.R_OeisA135508_conjecture_R2_H2_R1

open OeisA135508

/-- The larger prime divides the square of the smaller prime plus two. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → 5 ≤ q → q ≤ r → r < q^2 →
    (q*r+2).Prime → r ∣ q^2+2 → q ∣ x (q*r) ∨ r ∣ x (q*r)

/-- The complementary balanced semiprimes. -/
def H2 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → 5 ≤ q → q ≤ r → r < q^2 →
    (q*r+2).Prime → ¬ r ∣ q^2+2 → q ∣ x (q*r) ∨ r ∣ x (q*r)

/-- The square-divisor branch of the balanced-semiprime step. -/
theorem square_case : H1 := by
  intro q r hq _ _ order _ _ square
  exact OeisA135508.SquareIndex.factor_by hq square (by
    simpa only [pow_two] using Nat.mul_le_mul_left q order)

/-- The square case is already proved, so the complementary case suffices for the parent. -/
theorem remaining_iff_parent : H2 ↔ OMA.R_OeisA135508_conjecture_R2.H2 := by
  constructor
  · intro other q r hq hr h5 order upper hp
    by_cases divides : r ∣ q^2 + 2
    · exact square_case q r hq hr h5 order upper hp divides
    · exact other q r hq hr h5 order upper hp divides
  · intro parent q r hq hr h5 order upper hp _
    exact parent q r hq hr h5 order upper hp
end OMA.R_OeisA135508_conjecture_R2_H2_R1
end
-- STEP OeisA135508.conjecture.R2.H2.R1.H1
example : OMA.R_OeisA135508_conjecture_R2_H2_R1.H1 := by
  unfold OMA.R_OeisA135508_conjecture_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA135508.conjecture.R2.H2.R1.H1
-- END OeisA135508.conjecture.R2.H2.R1

-- BEGIN OeisA153330.conjecture3.R1
section

-- Reduction OeisA153330.conjecture3.R1 of Collatz step differences — conjecture3
-- Credit: @mbilenko03

/-!
# Collatz step differences: a 5x+8y law from a uniform bound on the Collatz ratio

For a terminating `n` with `k` steps, `U` odd steps and `E = k - U` halvings, telescoping the
Collatz map gives `1 = n * 3^U / 2^E * P(n)` with `P(n) = ∏ (1 + 1/(3x))` over the odd iterates
`x ≠ 1`. So `P(n) = 2^E / (3^U * n) ≥ 1` always. If moreover `P(m) < 4/3` for every `m`, then
for `n ≥ 8` the ratio `3^(U'-U) / 2^(E'-E)` (primes for `n+1`) lies strictly between `2/3` and
`4/3`, and every integer pair `(du, de)` with that property has `du + de` equal to `1`, `3`, `6`
or of the form `±(5x+8y)`. Since `a(n) = du + de`, this gives conjecture 3 (the cases `n < 8`
are computed directly).

* `H1` (elementary, a finite check): the arithmetic statement about `(du, de)` above, phrased
  with the four natural-number inequalities that the two trajectories provide.
* `H2` (open core): the uniform bound `3 * 2^E < 4 * 3^U * n`, i.e. `P(n) < 4/3`, for every
  terminating `n ≥ 1`. Numerically the supremum of `P(n)` for `n ≤ 10^8` is about `1.2531`
  (attained at `n = 993`), well below `4/3`.

`main` proves the invariant `3^U * n ≤ 2^E * T^k(n)` by induction, the small cases by
computation, and assembles the rest.
-/

namespace OMA.R_OeisA153330_conjecture3_R1

open OeisA153330

/-- Elementary: if the trajectories of `n ≥ 8` and `n + 1` have `a, c` odd steps and `b, d`
halvings with `1 ≤ 2^b / (3^a n) < 4/3` and `1 ≤ 2^d / (3^c (n+1)) < 4/3`, then the step
difference `(c + d) - (a + b)` is `1`, `3`, `6`, or has absolute value `5x + 8y`. -/
def H1 : Prop :=
  ∀ a b c d n : ℕ, 8 ≤ n → 3 ^ a * n ≤ 2 ^ b → 3 * 2 ^ b < 4 * (3 ^ a * n) →
    3 ^ c * (n + 1) ≤ 2 ^ d → 3 * 2 ^ d < 4 * (3 ^ c * (n + 1)) →
    ((c + d : ℤ) - (a + b) = 1 ∨ (c + d : ℤ) - (a + b) = 3 ∨ (c + d : ℤ) - (a + b) = 6 ∨
      ∃ x y : ℕ, ((c + d : ℤ) - (a + b)).natAbs = 5 * x + 8 * y)

/-- Open core: for every terminating `n ≥ 1` with `k` Collatz steps of which `U` are odd,
`3 * 2^(k - U) < 4 * 3^U * n`, i.e. the Collatz ratio `2^E / (3^U n)` stays below `4/3`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 0 < n → collatzSteps n = some k →
    3 * 2 ^ (k - ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card) <
      4 * (3 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card * n)

lemma iter_eq_one_of_steps {n k : ℕ} (h : collatzSteps n = some k) :
    collatzStep^[k] n = 1 := by
  unfold collatzSteps at h
  split_ifs at h with h0 hex
  · obtain rfl := Option.some.inj h
    exact Nat.sInf_mem hex

lemma card_succ (n k : ℕ) :
    ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card =
      ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card +
        (if collatzStep^[k] n % 2 = 1 then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma ratio_inv (n : ℕ) : ∀ k : ℕ,
    ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ k ∧
    3 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card * n ≤
      2 ^ (k - ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card) *
        collatzStep^[k] n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hle, hineq⟩ := ih
    rw [card_succ, Function.iterate_succ_apply']
    generalize ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card = u at hle hineq ⊢
    generalize collatzStep^[k] n = x at hineq ⊢
    by_cases hx : x % 2 = 1
    · have h0 : ¬ x % 2 = 0 := by omega
      rw [if_pos hx]
      simp only [collatzStep, if_neg h0]
      refine ⟨by omega, ?_⟩
      have hk : k + 1 - (u + 1) = k - u := by omega
      rw [hk, pow_succ]
      have hp : 0 < 2 ^ (k - u) := pow_pos (by norm_num) _
      calc 3 ^ u * 3 * n = 3 * (3 ^ u * n) := by ring
        _ ≤ 3 * (2 ^ (k - u) * x) := Nat.mul_le_mul_left 3 hineq
        _ ≤ 2 ^ (k - u) * (3 * x + 1) := by nlinarith
    · have h0 : x % 2 = 0 := by omega
      rw [if_neg hx, add_zero]
      simp only [collatzStep, h0, if_true]
      refine ⟨by omega, ?_⟩
      have hk : k + 1 - u = (k - u) + 1 := by omega
      rw [hk, pow_succ]
      have hd : 2 * (x / 2) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
      calc 3 ^ u * n ≤ 2 ^ (k - u) * x := hineq
        _ = 2 ^ (k - u) * 2 * (x / 2) := by rw [mul_assoc, hd]

lemma steps_eq {n k : ℕ} (hn : n ≠ 0) (h : IsLeast {j : ℕ | (collatzStep^[j]) n = 1} k) :
    collatzSteps n = some k := by
  have hex : ∃ j, (collatzStep^[j]) n = 1 := ⟨k, h.1⟩
  rw [collatzSteps, if_neg hn, if_pos hex, h.csInf_eq]

lemma a_5 : a 5 = some 3 := by
  have h5 : IsLeast {k : ℕ | (collatzStep^[k]) 5 = 1} 5 := by
    constructor
    · rfl
    · intro k hk; by_contra! h; interval_cases k <;> revert hk <;> decide
  have h6 : IsLeast {k : ℕ | (collatzStep^[k]) 6 = 1} 8 := by
    constructor
    · rfl
    · intro k hk; by_contra! h; interval_cases k <;> revert hk <;> decide
  rw [a, if_neg (by omega), steps_eq (by omega) h6, steps_eq (by omega) h5]; rfl

lemma a_6 : a 6 = some 8 := by
  have h6 : IsLeast {k : ℕ | (collatzStep^[k]) 6 = 1} 8 := by
    constructor
    · rfl
    · intro k hk; by_contra! h; interval_cases k <;> revert hk <;> decide
  have h7 : IsLeast {k : ℕ | (collatzStep^[k]) 7 = 1} 16 := by
    constructor
    · rfl
    · intro k hk; by_contra! h; interval_cases k <;> revert hk <;> decide
  rw [a, if_neg (by omega), steps_eq (by omega) h7, steps_eq (by omega) h6]; rfl

lemma a_7 : a 7 = some (-13) := by
  have h7 : IsLeast {k : ℕ | (collatzStep^[k]) 7 = 1} 16 := by
    constructor
    · rfl
    · intro k hk; by_contra! h; interval_cases k <;> revert hk <;> decide
  have h8 : IsLeast {k : ℕ | (collatzStep^[k]) 8 = 1} 3 := by
    constructor
    · rfl
    · intro k hk; by_contra! h; interval_cases k <;> revert hk <;> decide
  rw [a, if_neg (by omega), steps_eq (by omega) h8, steps_eq (by omega) h7]; rfl
end OMA.R_OeisA153330_conjecture3_R1
end
-- STEP OeisA153330.conjecture3.R1.H1
example : OMA.R_OeisA153330_conjecture3_R1.H1 := by
  unfold OMA.R_OeisA153330_conjecture3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA153330.conjecture3.R1.H1
-- END OeisA153330.conjecture3.R1

-- BEGIN OeisA1599.eq_one_of_odd_of_a.R1
section

-- Reduction OeisA1599.eq_one_of_odd_of_a.R1 of Ore's conjecture on odd harmonic numbers
-- Credit: @marcusbuffett

/-!
# Ore's harmonic numbers: prime powers, and the open rest

Ore's conjecture says that `1` is the only odd harmonic number (a number `n` for which
`σ(n) ∣ n * τ(n)`, that is, the harmonic mean of the divisors is an integer).

* `H1` (Ore, On the averages of the divisors of a number, Amer. Math. Monthly 55 (1948)): no
  prime power is harmonic. For `n = p^k` the divisor sum `1 + p + ⋯ + p^k` is coprime to `p^k`,
  so it would have to divide `k + 1`, and it is larger.
* `H2`: an odd harmonic number that is not a prime power equals `1`. This is the open problem
  and stays open.
-/

namespace OMA.R_OeisA1599_eq_one_of_odd_of_a_R1

/-- No prime power is a harmonic number. -/
def H1 : Prop :=
  ∀ n : ℕ, IsPrimePow n → ¬ OeisA1599.A n

/-- The open part: odd harmonic numbers that are not prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, OeisA1599.A n → Odd n → ¬ IsPrimePow n → n = 1
end OMA.R_OeisA1599_eq_one_of_odd_of_a_R1
end
-- STEP OeisA1599.eq_one_of_odd_of_a.R1.H1
example : OMA.R_OeisA1599_eq_one_of_odd_of_a_R1.H1 := by
  unfold OMA.R_OeisA1599_eq_one_of_odd_of_a_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA1599.eq_one_of_odd_of_a.R1.H1
-- END OeisA1599.eq_one_of_odd_of_a.R1

-- BEGIN OeisA160324.conjecture1.R1
section

-- Reduction OeisA160324.conjecture1.R1 of Number of ways to express n as the sum of a square, a pentagonal number and a hexagonal number — conjecture1
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The range Sun verified, and the tail

`a n` counts the representations of `n` as a square plus a pentagonal number plus
a hexagonal number, that is `polygonalNumber 3 x + polygonalNumber 4 y +
polygonalNumber 5 z`, and the conjecture is `0 < a n` for every `n`.

The OEIS entry A160324 records the computation. In the general form of the
conjecture (`polygonalNumber (m+1)` through `polygonalNumber (2*m)`, one term each) Sun verified the case
`m = 3`, which is this one, for `n` up to `10 ^ 6`; the statement of the entry is
that this was done in Aug 2009.

So the published knowledge is a finite range. The split cuts exactly there:

* `H1`: `0 < a n` for `n ≤ 10 ^ 6`, the verified range. This half is a finite
  check: for each `n` it exhibits one triple, and the definition of `a` searches
  a bounded box, so the claim is decidable term by term.
* `H2`: `0 < a n` for `n > 10 ^ 6`. The tail. Nothing is known here, and it is
  where the difficulty lives: the three polygonal sequences together have
  density zero representations for a typical `n`, so an affirmative answer needs
  structure, not counting.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `10 ^ 6`.
-/

namespace OMA.R_OeisA160324_conjecture1_R1

/-- The verified range: Sun's computation for `m = 3`, `n` up to `10 ^ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000000 → 0 < OeisA160324.a n

/-- The open tail past the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → 0 < OeisA160324.a n
end OMA.R_OeisA160324_conjecture1_R1
end
-- STEP OeisA160324.conjecture1.R1.H1
example : OMA.R_OeisA160324_conjecture1_R1.H1 := by
  unfold OMA.R_OeisA160324_conjecture1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA160324.conjecture1.R1.H1
-- END OeisA160324.conjecture1.R1

-- BEGIN OeisA160324.conjecture2.R1
section

/- H1 isolates the four small dimensions. H2 has finite certificates using
three and four squares. H3 follows uniformly from the four-square theorem. -/

namespace OMA.R_OeisA160324_conjecture2_R1

/-- The four remaining dimensions, with n unrestricted. -/
def H1 : Prop := ∀ m : ℕ, 2 < m → m < 7 → ∀ n : ℕ,
  ∃ x : Fin m → ℕ, n = ∑ i : Fin m, OeisA160324.polygonalNumber (m + (i : ℕ) + 1) (x i)

/-- These dimensions admit finite residue covers and bounded initial checks. -/
def H2 : Prop := ∀ m : ℕ, 7 ≤ m → m < 66 → ∀ n : ℕ,
  ∃ x : Fin m → ℕ, n = ∑ i : Fin m, OeisA160324.polygonalNumber (m + (i : ℕ) + 1) (x i)

/-- These dimensions admit a uniform consecutive-order construction. -/
def H3 : Prop := ∀ m : ℕ, 66 ≤ m → ∀ n : ℕ,
  ∃ x : Fin m → ℕ, n = ∑ i : Fin m, OeisA160324.polygonalNumber (m + (i : ℕ) + 1) (x i)
end OMA.R_OeisA160324_conjecture2_R1
end
-- STEP OeisA160324.conjecture2.R1.H2
example : OMA.R_OeisA160324_conjecture2_R1.H2 := by
  unfold OMA.R_OeisA160324_conjecture2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA160324.conjecture2.R1.H2
-- STEP OeisA160324.conjecture2.R1.H3
example : OMA.R_OeisA160324_conjecture2_R1.H3 := by
  unfold OMA.R_OeisA160324_conjecture2_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA160324.conjecture2.R1.H3
-- END OeisA160324.conjecture2.R1

-- BEGIN OeisA160324.conjecture2.R1.H2.R1
section

/- In dimensions 12 through 65, Lagrange's four-square theorem and finite
residue covers settle every target. The five lower dimensions use ternary forms. -/
namespace OMA.R_OeisA160324_conjecture2_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 7 ≤ m → m < 12 → ∀ n : ℕ,
  ∃ x : Fin m → ℕ, n = ∑ i : Fin m, OeisA160324.polygonalNumber (m+(i:ℕ)+1) (x i)

def H2 : Prop := ∀ m : ℕ, 12 ≤ m → m < 66 → ∀ n : ℕ,
  ∃ x : Fin m → ℕ, n = ∑ i : Fin m, OeisA160324.polygonalNumber (m+(i:ℕ)+1) (x i)
end OMA.R_OeisA160324_conjecture2_R1_H2_R1
end
-- STEP OeisA160324.conjecture2.R1.H2.R1.H1
example : OMA.R_OeisA160324_conjecture2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA160324_conjecture2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA160324.conjecture2.R1.H2.R1.H1
-- STEP OeisA160324.conjecture2.R1.H2.R1.H2
example : OMA.R_OeisA160324_conjecture2_R1_H2_R1.H2 := by
  unfold OMA.R_OeisA160324_conjecture2_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA160324.conjecture2.R1.H2.R1.H2
-- END OeisA160324.conjecture2.R1.H2.R1

-- BEGIN OeisA1818.conjecture2.R1
section

/-! # A reduction for Sun's permanent congruence

The two matrix identities are the Cayley-to-Cauchy formula and the signed
Cauchy permanent evaluation in Yang and Zhang, arXiv:2605.19502, Proposition 17
and Theorem 2. The scalar congruence is proved here by pairing the even
multiples on opposite sides of p.
-/
-- Credit: @steveDOTdigital

namespace OMA.R_OeisA1818_conjecture2_R1
open Finset

-- Each pair (p-r)(p+r) contributes minus the square of one odd r.
private theorem pair_factors (p h : ℕ) (ph : p=h+h+1) :
    (∏ i ∈ range (p-1), 2*((i : ZMod (p^2))+1)) = (-1 : ZMod (p^2))^h * (OeisA1818.a h : ZMod (p^2)) := by
  let f (i : ℕ) : ZMod (p^2) := 2*(i+1)
  have e : p-1=h+h := by omega
  have zero_sq : (p : ZMod (p^2))^2=0 := by
    rw [←Nat.cast_pow]
    exact ZMod.natCast_self _
  have pc : (p : ZMod (p^2)) = h+h+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod (p^2))) ph
  change (∏ i ∈ range (p-1), f i) = _
  rw [e,prod_range_add,←prod_range_reflect f h,←prod_mul_distrib]
  calc
    _ = ∏ j ∈ range h, (-1 : ZMod (p^2)) * (2*(j : ZMod (p^2))+1)^2 := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have diff : h-1-j+1+j=h := by omega
      have castd : ((h-1-j : ℕ) : ZMod (p^2))+1+j=h := by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod (p^2))) diff
      let r : ZMod (p^2) := 2*(j : ZMod (p^2))+1
      have left : f (h-1-j)=(p : ZMod (p^2))-r := by
        dsimp [f,r]; linear_combination 2*castd - pc
      have right : f (h+j)=(p : ZMod (p^2))+r := by
        dsimp [f,r]; push_cast; linear_combination -pc
      rw [left,right]
      change (_-r)*(_+r) = -1*r^2
      linear_combination zero_sq
    _ = _ := by
      rw [prod_mul_distrib,prod_pow]
      simp [OeisA1818.a]

/-- The matching expansion relates the two permanents by the product of the even multiples. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p≠2 →
  Matrix.permanent (fun i j : Fin (p-1) => OeisA1818.fEntry (p:=p) (i.val+1) (j.val+1)) = (∏ i ∈ range (p-1), 2*((i : ZMod (p^2))+1)) * Matrix.permanent (fun i j : Fin (p-1) =>
    if i=j then 0 else ((i.val : ZMod (p^2)) - j.val)⁻¹)

/-- The reciprocal-difference permanent is a sign modulo the square of the prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p≠2 →
  Matrix.permanent (fun i j : Fin (p-1) =>
    if i=j then 0 else ((i.val : ZMod (p^2)) - j.val)⁻¹) = (-1 : ZMod (p^2))^((p-1)/2)
end OMA.R_OeisA1818_conjecture2_R1
end
-- STEP OeisA1818.conjecture2.R1.H1
example : OMA.R_OeisA1818_conjecture2_R1.H1 := by
  unfold OMA.R_OeisA1818_conjecture2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA1818.conjecture2.R1.H1
-- STEP OeisA1818.conjecture2.R1.H2
example : OMA.R_OeisA1818_conjecture2_R1.H2 := by
  unfold OMA.R_OeisA1818_conjecture2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA1818.conjecture2.R1.H2
-- END OeisA1818.conjecture2.R1
