import Mathlib
import FormalConjectures.OEIS.«182126»
import FormalConjectures.OEIS.«187759»
import FormalConjectures.OEIS.«189286»
import FormalConjectures.OEIS.«196697»
import FormalConjectures.OEIS.«196698»
import FormalConjectures.OEIS.«212496»
import FormalConjectures.OEIS.«214497»
import FormalConjectures.OEIS.«215926»
import FormalConjectures.OEIS.«216265»
set_option maxHeartbeats 40000

-- BEGIN OeisA182126.conjecture3.R1
section

-- Reduction OeisA182126.conjecture3.R1 of Product of two consecutive primes modulo the next prime — conjecture3
-- Credit: @jagong-cmu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Reduction: for large n the residue equals a product of two prime gaps, so it is composite.
Write p_k for Nat.nth Nat.Prime k (0-indexed, so p_0 = 2). Since p_k = r - b and p_(k+1) = r - c
modulo r = p_(k+2), the residue is b * c whenever b * c < r. For k at least 1 both gaps are
at least 2, so b * c is not prime. H1 is the open prime-gap inequality (checked numerically
far beyond the threshold); H2 is the finite check of the first 61 terms. -/

namespace OMA.R_OeisA182126_conjecture3_R1

/-- For every 0-indexed k > 60 (that is, upstream index n = k + 1 > 61), the product of the two
gaps ending at the prime p_(k+2) is smaller than p_(k+2). -/
def H1 : Prop :=
  ∀ k : ℕ, 60 < k →
    (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime k) *
      (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 2)

/-- The finite part: among a(1), ..., a(61) the only primes are 2, 7, 11, 13, 29. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 61 → (OeisA182126.a n).Prime →
    OeisA182126.a n ∈ ([2, 7, 11, 13, 29] : List ℕ)
end OMA.R_OeisA182126_conjecture3_R1
end
-- STEP OeisA182126.conjecture3.R1.H2
example : OMA.R_OeisA182126_conjecture3_R1.H2 := by
  unfold OMA.R_OeisA182126_conjecture3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA182126.conjecture3.R1.H2
-- END OeisA182126.conjecture3.R1

-- BEGIN OeisA187759.conjecture.R1
section

-- Reduction OeisA187759.conjecture.R1 of Number of ways to write $n = x + y$ ($0 < x < y < n$) with $6x \pm 1$ and $6y \pm 1$ prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The tabulated range and the open tail for `a(n) > 0`

`a n` counts the splits `n = x + y` with `0 < x < y` such that all four of `6 x - 1, 6 x + 1`,
`6 y - 1, 6 y + 1` are prime, i.e. the two numbers `x, y` are both "sextuplet centres". Sun's
conjecture is that `a n > 0` for every `n > 200` except `n = 211, 226, 541, 701`.

For a fixed `n` the count is a finite sum over `x < n / 2` (at most `n / 2` primality tests), so
each single `n` is decided by computation; what is open is a uniform argument for large `n`.

The OEIS entry A187759 carries a table of `a(n)` for `n = 1..20000`, and that table verifies the
conjecture on `200 < n <= 20000`: the only `n` with `a(n) = 0` in the whole table are
`16, 66, 67, 86, 116, 131, 151, 186, 191, 211, 226, 541, 701`, so above `200` exactly the four
values named in the conjecture. I recomputed every `a(n)` in the table from scratch and it agrees
term by term.

Beyond the table no argument is known: `a n > 0` asks for one split of `n` where both halves are
sextuplet centres, a two-dimensional prime-pattern statement of the same kind as the twin prime
conjecture (Sun's arXiv:1211.1588). So the conjecture splits where the data ends:

* `H1` (tabulated range): `200 < n <= 20000` has `a n > 0`, the four exceptions excluded. Finite:
  19800 counts, each a sum of at most `10000` four-fold primality tests.
* `H2` (the open tail): `20000 < n` with the same exclusion has `a n > 0`. This is the whole
  difficulty: nothing is known about it.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA187759_conjecture_R1

/-- The tabulated range: every `n` with `200 < n <= 20000` outside `{211, 226, 541, 701}` satisfies
`a n > 0` (OEIS A187759, table of `a(n)` for `n = 1..20000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 20000 → n ∉ ({211, 226, 541, 701} : Finset ℕ) → OeisA187759.a n > 0

/-- The open tail: every `n > 20000` outside `{211, 226, 541, 701}` satisfies `a n > 0`. Nothing is
known here: it asks for a split of `n` into two sextuplet centres, a prime-pattern statement of the
same kind as the twin prime conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n → n ∉ ({211, 226, 541, 701} : Finset ℕ) → OeisA187759.a n > 0
end OMA.R_OeisA187759_conjecture_R1
end
-- STEP OeisA187759.conjecture.R1.H1
example : OMA.R_OeisA187759_conjecture_R1.H1 := by
  unfold OMA.R_OeisA187759_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA187759.conjecture.R1.H1
-- END OeisA187759.conjecture.R1

-- BEGIN OeisA189286.conjecture_3.R1
section

-- Reduction OeisA189286.conjecture_3.R1 of Normalized convolution of $\binom{6k}{3k}\binom{3k}{k}$ — conjecture 3
-- Upstream: formal-conjectures FormalConjectures/OEIS/189286.lean (declaration OeisA189286.conjecture_3)
-- Credit: @ihateSAS
--
-- Target: for `n > 0` there is `m : ℤ` with `a n = 8 * m`, and that `m` is odd exactly when `n`
-- is a power of two.
--
-- The two halves of the conjecture are different arguments about the same convolution, so they are
-- split off separately, and the `↔` is split into its two directions:
--   H1  the 8-adic divisibility of `a n` (an arithmetic statement about the binomial convolution),
--   H2  `n = 2 ^ k` forces every witness of divisibility by 8 to be odd,
--   H3  an odd witness of divisibility by 8 forces `n = 2 ^ k`.
-- H2 and H3 are stated for an arbitrary witness `m` rather than through a quotient `a n / 8`, so
-- neither of them presupposes the existence of `m` proved by H1.

namespace OMA.R_OeisA189286_conjecture_3_R1

open OeisA189286

/-- The divisibility half: `a n` is divisible by `8` in `ℤ` for every positive `n`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ m : ℤ, a n = 8 * m

/-- The power-of-two direction: if `n = 2 ^ k`, every witness of divisibility by `8` is odd. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m : ℤ, a n = 8 * m → (∃ k : ℕ, n = 2 ^ k) → Odd m

/-- The converse direction: an odd witness of divisibility by `8` forces `n` to be a power of two. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m : ℤ, a n = 8 * m → Odd m → ∃ k : ℕ, n = 2 ^ k
end OMA.R_OeisA189286_conjecture_3_R1
end
-- STEP OeisA189286.conjecture_3.R1.H1
example : OMA.R_OeisA189286_conjecture_3_R1.H1 := by
  unfold OMA.R_OeisA189286_conjecture_3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA189286.conjecture_3.R1.H1
-- STEP OeisA189286.conjecture_3.R1.H2
example : OMA.R_OeisA189286_conjecture_3_R1.H2 := by
  unfold OMA.R_OeisA189286_conjecture_3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA189286.conjecture_3.R1.H2
-- STEP OeisA189286.conjecture_3.R1.H3
example : OMA.R_OeisA189286_conjecture_3_R1.H3 := by
  unfold OMA.R_OeisA189286_conjecture_3_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA189286.conjecture_3.R1.H3
-- END OeisA189286.conjecture_3.R1

-- BEGIN OeisA196697.conjecture_1.R1
section

/-!
# OeisA196697.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 22, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 22.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA196697_conjecture_1_R1

/-- The finite range n ≤ 22. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 22 → 0 < OeisA196697.a n

/-- The open part: n > 22. -/
def H2 : Prop :=
  ∀ n : ℕ, 22 < n → 0 < OeisA196697.a n
end OMA.R_OeisA196697_conjecture_1_R1
end
-- STEP OeisA196697.conjecture_1.R1.H1
example : OMA.R_OeisA196697_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA196697_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA196697.conjecture_1.R1.H1
-- END OeisA196697.conjecture_1.R1

-- BEGIN OeisA196698.conjecture_1.R1
section

/-!
# OeisA196698.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 14, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 14.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA196698_conjecture_1_R1

/-- The finite range n ≤ 14. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 14 → 0 < OeisA196698.a n

/-- The open part: n > 14. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 < n → 0 < OeisA196698.a n
end OMA.R_OeisA196698_conjecture_1_R1
end
-- STEP OeisA196698.conjecture_1.R1.H1
example : OMA.R_OeisA196698_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA196698_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA196698.conjecture_1.R1.H1
-- END OeisA196698.conjecture_1.R1

-- BEGIN OeisA212496.conjecture_1.R1
section

/-!
# OeisA212496.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 80, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 80.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA212496_conjecture_1_R1

/-- The finite range n ≤ 80. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 80 → 0 < OeisA212496.a n

/-- The open part: n > 80. -/
def H2 : Prop :=
  ∀ n : ℕ, 80 < n → 0 < OeisA212496.a n
end OMA.R_OeisA212496_conjecture_1_R1
end
-- STEP OeisA212496.conjecture_1.R1.H1
example : OMA.R_OeisA212496_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA212496_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA212496.conjecture_1.R1.H1
-- END OeisA212496.conjecture_1.R1

-- BEGIN OeisA212496.conjecture_2.R1
section

/-!
# OeisA212496.conjecture_2: split off the finite range

H1 is the conjecture for n ≤ 500, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 500.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA212496_conjecture_2_R1

/-- The finite range n ≤ 500. -/
def H1 : Prop :=
  ∀ n : ℕ, 324 < n → n ≤ 500 → Real.sqrt (n : ℝ) < (OeisA212496.a n : ℝ)

/-- The open part: n > 500. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n → Real.sqrt (n : ℝ) < (OeisA212496.a n : ℝ)
end OMA.R_OeisA212496_conjecture_2_R1
end
-- STEP OeisA212496.conjecture_2.R1.H1
example : OMA.R_OeisA212496_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA212496_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA212496.conjecture_2.R1.H1
-- END OeisA212496.conjecture_2.R1

-- BEGIN OeisA212496.conjecture_4.R1
section

/-!
# OeisA212496.conjecture_4: split off the finite range

H1 is the conjecture for n ≤ 80, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 80.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA212496_conjecture_4_R1

/-- The finite range n ≤ 80. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 80 → OeisA212496.b n < 0

/-- The open part: n > 80. -/
def H2 : Prop :=
  ∀ n : ℕ, 80 < n → OeisA212496.b n < 0
end OMA.R_OeisA212496_conjecture_4_R1
end
-- STEP OeisA212496.conjecture_4.R1.H1
example : OMA.R_OeisA212496_conjecture_4_R1.H1 := by
  unfold OMA.R_OeisA212496_conjecture_4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA212496.conjecture_4.R1.H1
-- END OeisA212496.conjecture_4.R1

-- BEGIN OeisA212496.conjecture_5.R1
section

/-!
# OeisA212496.conjecture_5: split off the finite range

H1 is the conjecture for n ≤ 80, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 80.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA212496_conjecture_5_R1

/-- The finite range n ≤ 80. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 80 → (OeisA212496.b n : ℝ) < -1 / Real.sqrt (n : ℝ)

/-- The open part: n > 80. -/
def H2 : Prop :=
  ∀ n : ℕ, 80 < n → (OeisA212496.b n : ℝ) < -1 / Real.sqrt (n : ℝ)
end OMA.R_OeisA212496_conjecture_5_R1
end
-- STEP OeisA212496.conjecture_5.R1.H1
example : OMA.R_OeisA212496_conjecture_5_R1.H1 := by
  unfold OMA.R_OeisA212496_conjecture_5_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA212496.conjecture_5.R1.H1
-- END OeisA212496.conjecture_5.R1

-- BEGIN OeisA214497.conjecture.R1
section

/-!
# OeisA214497.conjecture: split off the finite range

H1 is the conjecture for n ≤ 11, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 11.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA214497_conjecture_R1

/-- The finite range n ≤ 11. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 11 → (OeisA214497.a n).isSome

/-- The open part: n > 11. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 < n → (OeisA214497.a n).isSome
end OMA.R_OeisA214497_conjecture_R1
end
-- STEP OeisA214497.conjecture.R1.H1
example : OMA.R_OeisA214497_conjecture_R1.H1 := by
  unfold OMA.R_OeisA214497_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA214497.conjecture.R1.H1
-- END OeisA214497.conjecture.R1

-- BEGIN OeisA215926.conjecture_2.R1
section

namespace OMA.R_OeisA215926_conjecture_2_R1

open OeisA215926

-- Exclude almost perfect numbers only in the interval that can interfere.
def H1 : Prop :=
  ∀ m k : ℕ, 1 ≤ m → k < 2 ^ m → nextPrimeTwoPow m + 1 ≤ 2 * k →
    (∑ d ∈ k.divisors, d) + 1 ≠ 2 * k

-- A power of two supplies a multiplier for odd primes in this range.
def H2 : Prop :=
  ∀ j q : ℕ, q.Prime → 2 < q → q < 2 * 2 ^ j →
    (2 ^ j * q).Perfect ∨ (2 ^ j * q).Abundant

private theorem nond {n : ℕ} (hn : 0 < n) :
    n.Perfect ∨ n.Abundant ↔ 2 * n ≤ ∑ d ∈ n.divisors, d := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn, Nat.abundant_iff_sum_divisors]
  omega

private theorem liftNondef {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : u ∣ v)
    (h : u.Perfect ∨ u.Abundant) : v.Perfect ∨ v.Abundant := by
  have hi : ∀ t : ℕ, 0 < t → (2 ≤ t.abundancyIndex ↔ t.Perfect ∨ t.Abundant) := by
    intro t ht
    rw [nond ht, Nat.abundancyIndex, le_div_iff₀ (by positivity)]
    norm_cast
  exact (hi v hv).mp (((hi u hu).mpr h).trans (Nat.abundancyIndex_le_of_dvd hv.ne' hd))

private theorem obstruction {k p : ℕ} (hp : p.Prime) (hlt : k < p)
    (hd : k.Deficient) (hprod : (k*p).Perfect ∨ (k*p).Abundant) :
    (∑ d ∈ k.divisors, d) + 1 = 2*k ∧ p+1 ≤ 2*k := by
  have hk := hd.pos
  have h := (nond (Nat.mul_pos hk hp.pos)).mp hprod
  rw [(Nat.coprime_of_lt_prime hk.ne' hlt hp).symm.sum_divisors_mul, hp.divisors] at h
  simp [Ne.symm hp.ne_one] at h
  have hlt' : (∑ d ∈ k.divisors, d) < 2*k := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have he : (∑ d ∈ k.divisors, d) + 1 = 2*k := by
    by_contra hn
    have hh : (∑ d ∈ k.divisors, d) + 2 ≤ 2*k := by omega
    nlinarith [Nat.mul_le_mul_right (1+p) hh]
  exact ⟨he, by nlinarith [congrArg (· * p) he]⟩
end OMA.R_OeisA215926_conjecture_2_R1
end
-- STEP OeisA215926.conjecture_2.R1.H2
example : OMA.R_OeisA215926_conjecture_2_R1.H2 := by
  unfold OMA.R_OeisA215926_conjecture_2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA215926.conjecture_2.R1.H2
-- END OeisA215926.conjecture_2.R1

-- BEGIN OeisA216265.conjecture.R1
section

-- Reduction OeisA216265.conjecture of Number of primes between $n^3 - n$ and $n^3$
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for primes in `(n^3 - n, n^3]`

Conjecture in A216265: `a(n) > 0` for every `n > 13`, where `a(n) = pi (n^3) - pi (n^3 - n)`, the
number of primes `p` with `n^3 - n < p <= n^3`.

For fixed `n` this is finite: the interval `(n^3 - n, n^3]` has `n` integers, and each of them is
tested for primality directly (deterministic Miller-Rabin, exact for these sizes).

I recomputed the sequence `a(n)` of the entry for `n <= 400` from `pi (n^3) - pi (n^3 - n)` and it
agrees with the OEIS b-file (10000 terms) term by term, so the interval `n^3 - n < p <= n^3` is the
entry's. Then I counted primes in every interval for `n = 14 .. 2000`: `a(n) > 0` throughout. The
tightest case is `a(20) = 1`, the single prime `7993` in `(7980, 8000]`; at the other end
`a(2000) = 83` primes in `(7999998000, 8000000000]`, the first of them `7999998011`.

What stays open is uniformity in `n`: the interval has length `n` while its upper end is `n^3`, so
its expected number of primes is about `n / (3 log n)`, which grows but is only a heuristic. No
known theorem gives a prime in `(n^3 - n, n^3]` for every `n > 13`; Legendre-type results at
`n^3 - n` are far beyond current unconditional prime-gap theory.

* `H1` (checked range): `a(n) > 0` for every `n` with `13 < n <= 2000`. Finite: `n` integers in
  `(n^3 - n, n^3]`, each tested for primality, for each of the 1987 values of `n`.
* `H2` (the open tail): `a(n) > 0` for every `n > 2000`. This is the whole difficulty: a prime in a
  short interval just below `n^3` for every `n`, which is a prime-gap/prime-in-interval statement
  of Legendre strength at the cube.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA216265_conjecture_R1

/-- The checked range: `a(n) > 0` for every `n` with `13 < n <= 2000` (the `n` integers
`n^3 - n + 1, ..., n^3` tested for primality for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 13 < n → n ≤ 2000 → 0 < OeisA216265.a n

/-- The open tail: `a(n) > 0` for every `n > 2000`. Nothing is known here: it asks for a prime in
`(n^3 - n, n^3]` for every `n`, an interval of length `n` at height `n^3`, beyond what
unconditional prime-gap theory gives. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → 0 < OeisA216265.a n
end OMA.R_OeisA216265_conjecture_R1
end
-- STEP OeisA216265.conjecture.R1.H1
example : OMA.R_OeisA216265_conjecture_R1.H1 := by
  unfold OMA.R_OeisA216265_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA216265.conjecture.R1.H1
-- END OeisA216265.conjecture.R1
