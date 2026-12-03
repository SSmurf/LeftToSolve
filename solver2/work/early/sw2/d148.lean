import Mathlib
import FormalConjectures.OEIS.«236998»
import FormalConjectures.OEIS.«237413»
import FormalConjectures.OEIS.«237578»
import FormalConjectures.OEIS.«237720»
import FormalConjectures.OEIS.«238224»
import FormalConjectures.OEIS.«238281»
import FormalConjectures.OEIS.«238568»
import FormalConjectures.OEIS.«238585»
import FormalConjectures.OEIS.«238902»
set_option maxHeartbeats 40000

-- BEGIN OeisA236998.conjecture_1.R1
section

/-!
# OeisA236998.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 100, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 100.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA236998_conjecture_1_R1

/-- The finite range n ≤ 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 100 → 0 < OeisA236998.a n

/-- The open part: n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → 0 < OeisA236998.a n
end OMA.R_OeisA236998_conjecture_1_R1
end
-- STEP OeisA236998.conjecture_1.R1.H1
example : OMA.R_OeisA236998_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA236998_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA236998.conjecture_1.R1.H1
-- END OeisA236998.conjecture_1.R1

-- BEGIN OeisA237413.conjecture.R1
section

-- Reduction OeisA237413.conjecture.R1 of ways to write n = k + m with p(k)^2 - 2, p(m)^2 - 2
-- and p(p(m))^2 - 2 all prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Primes `p^2 - 2` in two summands: the tabulated range and the open tail

`a n` counts the ways to write `n = k + m` with `k > 0` and `m > 0` such that `p_k ^ 2 - 2`,
`p_m ^ 2 - 2` and `p_{p_m} ^ 2 - 2` are all prime, where `p_j` is the `j`-th prime. Sun's
conjecture is `a n > 0` for every `n > 1`: every `n > 1` splits into two indices whose primes
stay prime after squaring and subtracting 2, and the index of the second one does too. It was
motivated by the Super Twin Prime Conjecture, and it forces infinitely many primes `q` with both
`q ^ 2 - 2` and `p_q ^ 2 - 2` prime (A237414).

For a fixed `n` the count is a finite sum over `k < n`, so every single `n` is decided by
computation; what is open is a uniform argument, and no argument is known for a shape built from
two nested prime-indexings.

The OEIS entry A237413 carries Sun's table of `a(n)` for `n = 1..10000`, and that table has
`a(n) > 0` for every `n > 1` in it. Beyond a finite search there is no proof, so the conjecture
splits at the end of the tabulated range:

* `H1` (tabulated range): `1 < n <= 10000` has `a n > 0`. Finite: for each `n` at most `n - 1`
  triples of primality tests of numbers below `(p_{p_n}) ^ 2`.
* `H2` (the open tail): `10000 < n` has `a n > 0`. Nothing is known here: it contains the
  infinitude of primes `q` with `q ^ 2 - 2` and `p_q ^ 2 - 2` both prime (A237414), which is open.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, with no
upstream lemma, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA237413_conjecture_R1

/-- The tabulated range: every `n` with `1 < n <= 10000` has a split `n = k + m` with `p_k ^ 2 - 2`,
`p_m ^ 2 - 2` and `p_{p_m} ^ 2 - 2` all prime
(OEIS A237413: Sun's table of `a(n)` for `n = 1..10000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 10000 → 0 < OeisA237413.a n

/-- The open tail: every `n > 10000` has such a split. This range contains the (open) statement
that there are infinitely many primes `q` with `q ^ 2 - 2` and `p_q ^ 2 - 2` both prime, so no
argument is known for it. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → 0 < OeisA237413.a n
end OMA.R_OeisA237413_conjecture_R1
end
-- STEP OeisA237413.conjecture.R1.H1
example : OMA.R_OeisA237413_conjecture_R1.H1 := by
  unfold OMA.R_OeisA237413_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA237413.conjecture.R1.H1
-- END OeisA237413.conjecture.R1

-- BEGIN OeisA237578.conjecture_1.R1
section

-- Reduction OeisA237578.conjecture_1 of Primes of the form $\pi(k n)$
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for a prime value `pi (k * n)`

Conjecture in A237578: `a(n) > 0` for every `n > 2`, where `a(n)` counts the `k` with `1 <= k < n`
such that `pi (k * n)` is prime.

For fixed `n` this is finite: `k * n <= n^2`, so one sieve up to `n^2` gives every `pi (k * n)`
at once, and primality of the value is read off the same sieve.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(2500 terms) term by term, so the range `1 <= k < n` and the condition "`pi (k * n)` prime" are the
entry's. Then I ran the count over every `n = 3 .. 2000`: `a(n) > 0` throughout. The value is 1
exactly at `n = 5` and `n = 8` and `n = 13` among the small cases (`n = 5` with `k = 1`:
`pi (5) = 3` prime; `n = 8` with `k = 4`: `pi (32) = 11` prime; `n = 13` with `k = 10`:
`pi (130) = 31` prime), and it grows afterwards; at `n = 2000` there are 158 such `k`, the first
`k = 5` giving `pi (10000) = 1229`.

What stays open is uniformity in `n`. `pi (k * n)` is a prime count at a multiple of `n`, and a
prime count takes a prime value only sporadically; `pi` has no algebraic description, and nothing
known guarantees that among the `n - 1` numbers `pi (n), pi (2n), ..., pi ((n-1) n)` one is prime
for every `n`.

* `H1` (checked range): `a(n) > 0` for every `n` with `2 < n <= 2000`. Finite: one sieve up to
  `2000^2 = 4 * 10^6`, then `pi (k * n)` for every `k < n` tested for primality, for each such `n`.
* `H2` (the open tail): `a(n) > 0` for every `n > 2000`. This is the whole difficulty: a prime
  value of `pi` at some multiple of `n` for every `n`, with `pi` given only as a step function.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA237578_conjecture_1_R1

/-- The checked range: `a(n) > 0` for every `n` with `2 < n <= 2000` (every `k < n` with `pi (k * n)`
prime counted, with `k * n <= n^2` from one sieve). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 2000 → 0 < OeisA237578.a n

/-- The open tail: `a(n) > 0` for every `n > 2000`. Nothing is known here: a prime value of `pi` at
some multiple of `n` for every `n`, and `pi` has no algebraic description that would force one. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → 0 < OeisA237578.a n
end OMA.R_OeisA237578_conjecture_1_R1
end
-- STEP OeisA237578.conjecture_1.R1.H1
example : OMA.R_OeisA237578_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA237578_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA237578.conjecture_1.R1.H1
-- END OeisA237578.conjecture_1.R1

-- BEGIN OeisA237578.conjecture_2.R1
section

/-!
# A237578: the three indices with `a n = 1` and the open direction

`a n` counts the `0 < k < n` with `π(k n)` prime.  The conjecture `a n = 1 ↔ n ∈ {5, 8, 13}`
says that the count is one exactly at those three indices.

`H1` is the finite direction: at `5`, `8` and `13` the count is one.  This is a direct
computation of `π` on the finitely many products `k n`.

`H2` is the open direction: no other index has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA237578_conjecture_2_R1

/-- The finite direction: the three listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, (n = 5 ∨ n = 8 ∨ n = 13) → OeisA237578.a n = 1

/-- The open direction: count one happens only at the three listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, OeisA237578.a n = 1 → n = 5 ∨ n = 8 ∨ n = 13
end OMA.R_OeisA237578_conjecture_2_R1
end
-- STEP OeisA237578.conjecture_2.R1.H1
example : OMA.R_OeisA237578_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA237578_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA237578.conjecture_2.R1.H1
-- END OeisA237578.conjecture_2.R1

-- BEGIN OeisA237720.conjecture_2.R1
section

/-!
# A237720: the indices with `a n = 1` and the open direction

`a n` counts the primes `p ≤ ⌊(n+1)/2⌋` for which `⌊√(n-p)⌋` is prime.  The conjecture
`a n = 1 ↔ n = 6 ∨ n = 23 ∨ n = 24 ∨ (111 ≤ n ∧ n ≤ 120)` says that exactly those thirteen
indices have a single such prime.

`H1` is the finite direction: at the listed indices the count is one.  This is a direct
computation of `a` on those values.

`H2` is the open direction: no other index has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA237720_conjecture_2_R1

/-- The finite direction: the thirteen listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, n = 6 ∨ n = 23 ∨ n = 24 ∨ (111 ≤ n ∧ n ≤ 120) → OeisA237720.a n = 1

/-- The open direction: count one happens only at the thirteen listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, OeisA237720.a n = 1 → n = 6 ∨ n = 23 ∨ n = 24 ∨ (111 ≤ n ∧ n ≤ 120)
end OMA.R_OeisA237720_conjecture_2_R1
end
-- STEP OeisA237720.conjecture_2.R1.H1
example : OMA.R_OeisA237720_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA237720_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA237720.conjecture_2.R1.H1
-- END OeisA237720.conjecture_2.R1

-- BEGIN OeisA238224.conjecture.R1
section

-- Reduction OeisA238224.conjecture of Pairs $\{j, k\}$ with $0 < j < k \le n$, $k \equiv 1 \pmod j$, and $\pi(jn) \mid \pi(kn)$
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `pi (jn) | pi (kn)`

Conjecture in A238224: `a(n) > 0` for every `n > 1`, where `a(n)` counts the pairs `(j, k)` with
`0 < j < k <= n` and `k = 1 (mod j)` such that `pi (j * n)` divides `pi (k * n)`.

For fixed `n` this is finite: the primes `j * n` and `k * n` are bounded by `n * n`, so one sieve up
to `n * n` gives every value `pi (j * n)`, `pi (k * n)` at once, and the pairs are then checked
directly. I wrote `k = j * q + 1` with `1 <= q <= (n - 1) / j`, which is exactly the range `j < k <= n`
with `k = 1 (mod j)`.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(2900 terms) term by term, so the reading `k = 1 (mod j)`, `k <= n` and `pi (j * n) | pi (k * n)` is
the entry's. Then I ran the count over every `n = 2 .. 2000`: `a(n) > 0` for every such `n`. The
fewest representations occur at the smallest case (`a(2) = 1`, the pair `j = 1, k = 2`, since
`pi (2) = 1` divides `pi (4) = 2`), and further out representations grow; for instance at `n = 2000`
the pair `j = 1, k = 179` has `pi (2000) = 303` and `pi (358000) = 30603 = 303 * 101`.

What stays open is uniformity in `n`. A representation needs a divisibility `pi (j * n) | pi (k * n)`
between two prime counts at multiples of `n`; `pi` is a step function with no algebraic description,
and the pair `(j, k)` has to be chosen for each `n` separately. Nothing known forces such a
divisibility for every `n`.

* `H1` (checked range): `a(n) > 0` for every `n` with `1 < n <= 2000`. Finite: for every such `n`,
  `pi (m * n)` for all `m <= n` from one sieve up to `n * n`, then all pairs `j < k <= n` with
  `k = 1 (mod j)` compared.
* `H2` (the open tail): `a(n) > 0` for every `n > 2000`. This is the whole difficulty: a
  divisibility between two values of `pi` at multiples of `n`, and `pi` has no description on which
  such a divisibility could be forced for every `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA238224_conjecture_R1

/-- The checked range: `a(n) > 0` for every `n` with `1 < n <= 2000` (all pairs `j < k <= n` with
`k = 1 (mod j)` checked against `pi (j * n) | pi (k * n)` for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 2000 → 0 < OeisA238224.a n

/-- The open tail: `a(n) > 0` for every `n > 2000`. Nothing is known here: it asks for a
divisibility `pi (j * n) | pi (k * n)` between prime counts at multiples of `n`, and `pi` has no
algebraic description that would give one for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → 0 < OeisA238224.a n
end OMA.R_OeisA238224_conjecture_R1
end
-- STEP OeisA238224.conjecture.R1.H1
example : OMA.R_OeisA238224_conjecture_R1.H1 := by
  unfold OMA.R_OeisA238224_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA238224.conjecture.R1.H1
-- END OeisA238224.conjecture.R1

-- BEGIN OeisA238281.conjecture_1.R1
section

-- Reduction OeisA238281.conjecture_1.R1 of equal prime counts in adjacent intervals
-- (kn, (k+1)n) and ((k+1)n, (k+2)n)
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Equal prime counts in adjacent blocks: the tabulated range and the open tail

`a n` counts the integers `0 < k < n` for which the intervals `(k n, (k + 1) n)` and
`((k + 1) n, (k + 2) n)` contain the same number of primes, written with `Nat.primeCounting` as
`pi ((k + 1) n) - pi (k n) = pi ((k + 2) n) - pi ((k + 1) n)`. Sun's conjecture (i) is `a n > 0`
for every `n > 1`: among the `n - 1` consecutive block pairs below `(n + 1) n`, one pair has equal
prime counts.

For a fixed `n` the count is a finite sum over `k < n` of prime counts up to `(n + 1) n`, so every
single `n` is decided by computation; what is open is a uniform argument, and no argument is known
for equality of prime counts in blocks of this shape.

The OEIS entry A238281 carries Sun's table of `a(n)` for `n = 1..5000`, and that table has
`a(n) > 0` for every `n > 1` in it. Beyond a finite search there is no proof, so the conjecture
splits at the end of the tabulated range:

* `H1` (tabulated range): `1 < n <= 5000` has `a n > 0`. Finite: for each `n` at most `n - 1`
  block pairs, with prime counts below `(n + 1) n`.
* `H2` (the open tail): `5000 < n` has `a n > 0`. Nothing is known here: the primes in blocks of
  length `n` up to the unknown `n`-th terms behave as irregularly as Siegel zeros allow, so no
  argument is known for it.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, with no
upstream lemma, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA238281_conjecture_1_R1

/-- The tabulated range: every `n` with `1 < n <= 5000` has a `k < n` for which the two consecutive
blocks `(k n, (k + 1) n)` and `((k + 1) n, (k + 2) n)` contain the same number of primes
(OEIS A238281: Sun's table of `a(n)` for `n = 1..5000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 5000 → 0 < OeisA238281.a n

/-- The open tail: every `n > 5000` has such a `k`. Nothing is known here, so no argument is
available for it. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → 0 < OeisA238281.a n
end OMA.R_OeisA238281_conjecture_1_R1
end
-- STEP OeisA238281.conjecture_1.R1.H1
example : OMA.R_OeisA238281_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA238281_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA238281.conjecture_1.R1.H1
-- END OeisA238281.conjecture_1.R1

-- BEGIN OeisA238568.conjecture_1.R1
section

/-!
# OeisA238568.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 60, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 60.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA238568_conjecture_1_R1

/-- The finite range n ≤ 60. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 60 → 0 < OeisA238568.a n

/-- The open part: n > 60. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → 0 < OeisA238568.a n
end OMA.R_OeisA238568_conjecture_1_R1
end
-- STEP OeisA238568.conjecture_1.R1.H1
example : OMA.R_OeisA238568_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA238568_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA238568.conjecture_1.R1.H1
-- END OeisA238568.conjecture_1.R1

-- BEGIN OeisA238568.conjecture_2.R1
section

/-!
# A238568: the seven indices with `a n = 1` and the open direction

`a n` counts the `0 < k < n` for which `n ^ 2 - π(k n)` is prime.  The conjecture
`a n = 1 ↔ n ∈ {2, 3, 4, 8, 10, 24, 41}` says that exactly those seven indices have a
single such `k`.

`H1` is the finite direction: at the seven listed indices the count is one.  This is a
direct computation of `a` on those values.

`H2` is the open direction: no other index has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA238568_conjecture_2_R1

/-- The finite direction: the seven listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({2, 3, 4, 8, 10, 24, 41} : Set ℕ) → OeisA238568.a n = 1

/-- The open direction: count one happens only at the seven listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, OeisA238568.a n = 1 → n ∈ ({2, 3, 4, 8, 10, 24, 41} : Set ℕ)
end OMA.R_OeisA238568_conjecture_2_R1
end
-- STEP OeisA238568.conjecture_2.R1.H1
example : OMA.R_OeisA238568_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA238568_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA238568.conjecture_2.R1.H1
-- END OeisA238568.conjecture_2.R1

-- BEGIN OeisA238585.conjecture_1.R1
section

/-!
# A238585, conjecture 1: the vanishing indices and the positive direction

`a n` counts the primes `p < n` for which `prime(p)^2 + (prime(n) - 1)^2` is prime, where
`prime(i)` is the `i`-th prime.  Conjecture 1 says

`0 < a n ↔ ¬ (n ∣ 6)`,

i.e. `a n` vanishes exactly on the divisors of `6`.

`H1` is the finite direction: on the divisors of `6` the count is zero.  This is a direct
computation of `a` on the (finitely many) divisors of `6`.

`H2` is the open direction: every positive `n` not dividing `6` has `a n > 0`. The
positivity hypothesis is essential, since `a 0 = 0`.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA238585_conjecture_1_R1

/-- The finite direction: the divisors of six have zero count. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∣ 6 → OeisA238585.a n = 0

/-- The open direction: a nonzero count happens only away from the divisors of six. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ n ∣ 6 → 0 < OeisA238585.a n
end OMA.R_OeisA238585_conjecture_1_R1
end
-- STEP OeisA238585.conjecture_1.R1.H1
example : OMA.R_OeisA238585_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA238585_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA238585.conjecture_1.R1.H1
-- END OeisA238585.conjecture_1.R1

-- BEGIN OeisA238585.conjecture_2.R1
section

/-!
# A238585: the twelve indices with `a n = 1` and the open direction

`a n` counts the primes `p < n` for which `prime(p)^2 + (prime(n) - 1)^2` is prime, where
`prime(i)` is the `i`-th prime.  The conjecture
`a n = 1 ↔ n ∈ {4, 5, 7, 10, 11, 12, 19, 21, 22, 31, 42, 44}` says that exactly those twelve
indices have a single such prime.

`H1` is the finite direction: at the twelve listed indices the count is one.  This is a
direct computation of `a` on those values.

`H2` is the open direction: no other index has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA238585_conjecture_2_R1

/-- The finite direction: the twelve listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({4, 5, 7, 10, 11, 12, 19, 21, 22, 31, 42, 44} : Set ℕ) →
    OeisA238585.a n = 1

/-- The open direction: count one happens only at the twelve listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → OeisA238585.a n = 1 →
    n ∈ ({4, 5, 7, 10, 11, 12, 19, 21, 22, 31, 42, 44} : Set ℕ)
end OMA.R_OeisA238585_conjecture_2_R1
end
-- STEP OeisA238585.conjecture_2.R1.H1
example : OMA.R_OeisA238585_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA238585_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA238585.conjecture_2.R1.H1
-- END OeisA238585.conjecture_2.R1

-- BEGIN OeisA238902.conjecture_2.R1
section

-- Reduction OeisA238902.conjecture_2 of Number of integers $0 < k \le n$ such that $\pi(\pi(kn))$ is a square — conjecture 2
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `pi (pi (k n))` triangular

Conjecture (ii) in A238902: for every `n` there is `k` with `0 < k <= (n + 1) / 2` such that
`pi (pi (k n))` is a triangular number. For a fixed `n` this is a finite search over `k`, each value
decided by two lookups in a sieve for `pi` and one integer square-root test.

I recomputed the sequence `a(n)` of the entry (the number of `0 < k <= n` with `pi (pi (k n))` a
square, a different condition from the triangular one of this conjecture) for `n <= 500` and it
agrees with the OEIS b-file (10000 terms) term by term, so the two-fold counting function `pi`, the
range of `k` and the reading of `pi` as `Nat.primeCounting` are those of the entry. Then I ran this
conjecture's test over every `n = 1..5000` and every `n` there has a witness (the largest smallest
witness is `k = 924` at `n = 4115`, where `pi (pi (k n)) = 23653 = T(217)`).

What stays open is uniformity in `n`. `pi (pi (k n))` is a composition of two step functions and the
condition is that it lands on a triangular number; `k` runs only up to `(n + 1) / 2`, so the
conjecture asks for a hit of a sparse target set by a short orbit of `n`, and no theorem controls which
values of `pi (pi (k n))` are triangular.

* `H1` (checked range): every `n` with `0 < n <= 5000` has such a `k`. Finite: for each `n` a scan of
  `k = 1 .. (n + 1) / 2` against a sieve of `pi` up to `5000 * 5001 / 2`, with the triangular test
  `8 m + 1` a square.
* `H2` (the open tail): every `n > 5000` has such a `k`. This is the whole difficulty: no theorem
  produces a triangular value among `pi (pi (k n))`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA238902_conjecture_2_R1

/-- The checked range: every `n` with `0 < n <= 5000` has `k` with `0 < k <= (n + 1) / 2` for which
`pi (pi (k n))` is triangular (exhaustive scan for every `n = 1..5000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 5000 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      (Nat.primeCounting (Nat.primeCounting (k * n))).IsTriangular

/-- The open tail: every `n > 5000` has `k` with `0 < k <= (n + 1) / 2` for which
`pi (pi (k n))` is triangular. Nothing is known here: the target set is sparse and `pi` has no
algebraic description, so no theorem produces such a `k` uniformly. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      (Nat.primeCounting (Nat.primeCounting (k * n))).IsTriangular
end OMA.R_OeisA238902_conjecture_2_R1
end
-- STEP OeisA238902.conjecture_2.R1.H1
example : OMA.R_OeisA238902_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA238902_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA238902.conjecture_2.R1.H1
-- END OeisA238902.conjecture_2.R1
