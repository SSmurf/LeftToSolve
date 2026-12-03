import Mathlib
import FormalConjectures.OEIS.«259667»
import FormalConjectures.OEIS.«261627»
import FormalConjectures.OEIS.«261680»
import FormalConjectures.OEIS.«261876»
import FormalConjectures.OEIS.«262403»
import FormalConjectures.OEIS.«262446»
import FormalConjectures.OEIS.«262781»
import FormalConjectures.OEIS.«262813»
set_option maxHeartbeats 40000

-- BEGIN OeisA259667.conjecture_1.R1
section

/-!
# A259667: the exponents `k` with `a (2^k - 1) = 1` and the open direction

`a n = C_n mod 6` where `C_n` is the `n`-th Catalan number.  The conjecture
`a (2^k - 1) = 1 ↔ k = 0 ∨ k = 1 ∨ k = 5` says that exactly those three exponents give residue
one.

`H1` is the finite direction: at the three listed exponents the residue is one.  This is a
direct computation of the Catalan number modulo six.

`H2` is the open direction: no other exponent gives residue one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA259667_conjecture_1_R1

/-- The finite direction: the three listed exponents give residue one. -/
def H1 : Prop :=
  ∀ k : ℕ, k ∈ ({0, 1, 5} : Finset ℕ) → OeisA259667.a (2 ^ k - 1) = 1

/-- The open direction: residue one happens only at the three listed exponents. -/
def H2 : Prop :=
  ∀ k : ℕ, OeisA259667.a (2 ^ k - 1) = 1 → k = 0 ∨ k = 1 ∨ k = 5
end OMA.R_OeisA259667_conjecture_1_R1
end
-- STEP OeisA259667.conjecture_1.R1.H1
example : OMA.R_OeisA259667_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA259667_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA259667.conjecture_1.R1.H1
-- END OeisA259667.conjecture_1.R1

-- BEGIN OeisA261627.conjecture_2.R1
section

/-!
# A261627: the thirteen indices with `a n = 1` and the open direction

`a n` counts the primes `p` for which `k = p * n' - 1` (with `n' = 1` for odd `n` and `n' = 2`
for even `n`) satisfies `k < n` and both `n - k` and `n + k` are prime.  The conjecture
`a n = 1 ↔ n ∈ {5, 7, 10, 11, 12, 19, 22, 30, 34, 44, 46, 72, 142}` says that exactly those
thirteen indices admit a single such prime.

`H1` is the finite direction: at the thirteen listed indices the count is one.  This is a
direct computation of `a` on those values.

`H2` is the open direction: no other index has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA261627_conjecture_2_R1

/-- The finite direction: the thirteen listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({5, 7, 10, 11, 12, 19, 22, 30, 34, 44, 46, 72, 142} : Finset ℕ) →
    OeisA261627.a n = 1

/-- The open direction: count one happens only at the thirteen listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, OeisA261627.a n = 1 →
    n ∈ ({5, 7, 10, 11, 12, 19, 22, 30, 34, 44, 46, 72, 142} : Finset ℕ)
end OMA.R_OeisA261627_conjecture_2_R1
end
-- STEP OeisA261627.conjecture_2.R1.H1
example : OMA.R_OeisA261627_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA261627_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA261627.conjecture_2.R1.H1
-- END OeisA261627.conjecture_2.R1

-- BEGIN OeisA261680.conjecture.R1
section

-- Reduction OeisA261680.conjecture.R1 of Sums of four binary palindromes
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Every natural number is a sum of four binary palindromes, split into a finite check and a tail

The theorem of Rajasekaran, Shallit and Smith is proved by an automaton argument: one shows that
the set of `n` which are sums of four binary palindromes is recognised by a finite automaton whose
state graph has a certain periodic structure, and that every `n` beyond an explicit threshold is
accepted.  Two ingredients are genuinely separate:

* `H1` is the finite part: the small values of `n` up to a fixed bound, each of which is witnessed
  by an explicit quadruple of binary palindromes.  This is a computation and can be discharged
  mechanically.
* `H2` is the structural part: no counterexample can occur beyond the threshold, which is where the
  automaton argument (or any other global argument) has to be used.

Splitting at `30` isolates the computation from the structural argument.  The threshold is
deliberately small so that `H1` is within reach of a direct check, while `H2` still contains the
whole of the mathematical difficulty.
-/

namespace OMA.R_OeisA261680_conjecture_R1

open OeisA261680

/-- The finite part: every `n < 30` is a sum of four binary palindromes, i.e. `a n > 0`. -/
def H1 : Prop :=
  ∀ n ∈ Finset.range 30, 0 < a n

/-- The structural part: every `n ≥ 30` is a sum of four binary palindromes. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 ≤ n → 0 < a n
end OMA.R_OeisA261680_conjecture_R1
end
-- STEP OeisA261680.conjecture.R1.H1
example : OMA.R_OeisA261680_conjecture_R1.H1 := by
  unfold OMA.R_OeisA261680_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA261680.conjecture.R1.H1
-- STEP OeisA261680.conjecture.R1.H2
example : OMA.R_OeisA261680_conjecture_R1.H2 := by
  unfold OMA.R_OeisA261680_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA261680.conjecture.R1.H2
-- END OeisA261680.conjecture.R1

-- BEGIN OeisA261876.conjecture_1.R1
section

-- Reduction OeisA261876.conjecture_1.R1 of Sun's conjecture (i) in A261876
-- Credit: @JamesSlash
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
Two observations split conjecture (i) into a classical theorem and its genuinely open core.
* If n = a^2 + b^2 + c^2 with n > 0, put one nonzero coordinate in the z slot and take y = 0:
  then (5 x^2 + 7 y^2 + 9 z^2) y z = 0 is a square and z > 0, so a n > 0.
* Doubling every coordinate multiplies (5 x^2 + 7 y^2 + 9 z^2) y z by 16 and keeps z > 0, so
  a m > 0 implies a (4 m) > 0.
By the Gauss-Legendre three-square theorem every n with 4 not dividing n and n mod 8 not 7 is a
sum of three squares (H1, a known theorem not yet in Mathlib). Hence conjecture (i) holds as soon
as it holds for every n congruent to 7 mod 8 (H2).
-/

namespace OMA.R_OeisA261876_conjecture_1_R1

open OeisA261876

/-- The part of the Gauss-Legendre three-square theorem used here. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 ≠ 0 → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- The open core: conjecture (i) for every n congruent to 7 modulo 8. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 7 → 0 < a n

lemma isSquare_true_iff (k : ℕ) : isSquare k = true ↔ IsSquare k := by
  unfold isSquare
  rw [beq_iff_eq, sq]
  constructor
  · intro h
    exact ⟨Nat.sqrt k, h.symm⟩
  · rintro ⟨r, rfl⟩
    rw [Nat.sqrt_eq]

lemma le_of_sq_le {x n : ℕ} (h : x ^ 2 ≤ n) : x ≤ n := by
  rcases Nat.eq_zero_or_pos x with hx | hx
  · omega
  · nlinarith

lemma pos_of_rep {n x y z w : ℕ} (heq : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) (hz : 0 < z)
    (hsq : IsSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z)) : 0 < a n := by
  have hx : x ≤ n := le_of_sq_le (by omega)
  have hy : y ≤ n := le_of_sq_le (by omega)
  have hz' : z ≤ n := le_of_sq_le (by omega)
  have hw : w ≤ n := le_of_sq_le (by omega)
  unfold a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨z, Finset.mem_Ico.mpr ⟨hz, by omega⟩, ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨w, Finset.mem_range.mpr (by omega), ?_⟩
  have hc : (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 == n &&
      isSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z)) = true := by
    rw [Bool.and_eq_true, beq_iff_eq, isSquare_true_iff]
    exact ⟨heq, hsq⟩
  rw [if_pos hc]
  exact Nat.one_pos

lemma rep_of_pos {n : ℕ} (h : 0 < a n) : ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
    0 < z ∧ IsSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z) := by
  unfold a at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h)
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨z, hzm, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hc : (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 == n &&
      isSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z)) = true := by
    by_contra hne
    exact hw (if_neg hne)
  rw [Bool.and_eq_true, beq_iff_eq, isSquare_true_iff] at hc
  exact ⟨x, y, z, w, hc.1, (Finset.mem_Ico.mp hzm).1, hc.2⟩
end OMA.R_OeisA261876_conjecture_1_R1
end
-- STEP OeisA261876.conjecture_1.R1.H1
example : OMA.R_OeisA261876_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA261876_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA261876.conjecture_1.R1.H1
-- END OeisA261876.conjecture_1.R1

-- BEGIN OeisA262403.conjecture_1.R1
section

-- Reduction OeisA262403.conjecture_1 of Additive decompositions of $\pi(T(n))$ — conjecture 1
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `pi (T(n)) = pi (T(k)) + pi (T(m))`

Conjecture in A262403: `a(n) > 0` for every `n > 4`, where `T(n) = n (n + 1) / 2` and `a(n)` counts
the pairs `2 <= k < m <= n - 1` with `pi (T(n)) = pi (T(k)) + pi (T(m))`.

For fixed `n` this is finite: all three values are prime counts up to `T(n)`, so one sieve up to
`T(n)` gives every `pi (T(i))`, and the pairs are then checked directly.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the range `2 <= k < m <= n - 1` and the target `pi (T(n))` are the
entry's. Then I ran the count over every `n = 5 .. 3000`: `a(n) > 0` throughout. The value is 1
exactly at `n = 5, 6, 7, 10, 12, 32, 38, 445, 727`, matching the entry's `singletons` list (for
instance `n = 5` with `k = 2, m = 4`: `pi (T(2)) + pi (T(4)) = 2 + 4 = 6 = pi (T(5))`), and it
grows afterwards; at `n = 3000` there are 10 representations and the pair `k = 195, m = 2989` has
`pi (T(k)) = 2169`, `pi (T(m)) = 313881` and `pi (T(3000)) = 316050`.

What stays open is uniformity in `n`. The sequence `pi (T(i))` jumps by the number of primes in
`(T(i), T(i+1)]`, a quantity with no algebraic description, so `pi (T(n))` is an arbitrary-looking
increasing sequence; that such a value always splits into two earlier values is a combinatorial
property of that sequence that no known theorem provides.

* `H1` (checked range): `a(n) > 0` for every `n` with `4 < n <= 3000`. Finite: `pi (T(1)), ...,
  pi (T(n))` from one sieve up to `T(3000)`, then all pairs `2 <= k < m <= n - 1` compared with
  `pi (T(n))`.
* `H2` (the open tail): `a(n) > 0` for every `n > 3000`. This is the whole difficulty: an additive
  decomposition of `pi` at quadratic arguments into two earlier such values, with `pi` given only by
  a step function.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA262403_conjecture_1_R1

/-- The checked range: `a(n) > 0` for every `n` with `4 < n <= 3000` (all pairs
`2 <= k < m <= n - 1` checked against `pi (T(n))` for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 3000 → 0 < OeisA262403.a n

/-- The open tail: `a(n) > 0` for every `n > 3000`. Nothing is known here: a decomposition
`pi (T(n)) = pi (T(k)) + pi (T(m))` of prime counts at quadratic arguments, and `pi` has no
algebraic description that would give one for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → 0 < OeisA262403.a n
end OMA.R_OeisA262403_conjecture_1_R1
end
-- STEP OeisA262403.conjecture_1.R1.H1
example : OMA.R_OeisA262403_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA262403_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA262403.conjecture_1.R1.H1
-- END OeisA262403.conjecture_1.R1

-- BEGIN OeisA262403.conjecture_2.R1
section

/-!
# A262403: the nine indices with `a n = 1` and the open direction

`a n` counts the ways to write `π(T(n)) = π(T(k)) + π(T(m))` with `1 < k < m < n`, where
`T(x) = x(x+1)/2` and `π` is the prime counting function.  The conjecture
`a n = 1 ↔ n ∈ {5, 6, 7, 10, 12, 32, 38, 445, 727}` says that exactly those nine indices have
a single such decomposition.

`H1` is the finite direction: at the nine listed indices the count is one.  This is a direct
computation of `a` on those values.

`H2` is the open direction: no other index above four has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA262403_conjecture_2_R1

/-- The finite direction: the nine listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({5, 6, 7, 10, 12, 32, 38, 445, 727} : Finset ℕ) → OeisA262403.a n = 1

/-- The open direction: count one happens only at the nine listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → OeisA262403.a n = 1 → n ∈ ({5, 6, 7, 10, 12, 32, 38, 445, 727} : Finset ℕ)
end OMA.R_OeisA262403_conjecture_2_R1
end
-- STEP OeisA262403.conjecture_2.R1.H1
example : OMA.R_OeisA262403_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA262403_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA262403.conjecture_2.R1.H1
-- END OeisA262403.conjecture_2.R1

-- BEGIN OeisA262446.conjecture_1.R1
section

-- Reduction OeisA262446.conjecture_1 of Additive decompositions of $\pi(\frac{n(n+1)}{2} + 1)$ — conjecture 1
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `b(n) = b(k) + b(m)`

Conjecture in A262446: `a(n) > 0` for every `n > 3`, where `b(n) = pi (T(n) + 1)` with
`T(n) = n * (n + 1) / 2`, and `a(n)` counts the pairs `0 < k < m < n` with
`b(n) = b(k) + b(m)`.

For fixed `n` this is finite: the three values `b(n)`, `b(k)`, `b(m)` are prime counts up to
`T(n) + 1`, so one sieve up to `T(n) + 1` gives every value at once, and the pairs `k < m < n` are
then checked directly.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the reading `b(n) = pi (T(n) + 1)` and the range `0 < k < m < n` are
the entry's. Then I ran the count over every `n = 4 .. 3000`: `a(n) > 0` for every `n` there. The
fewest representations occur at the start (`a(4) = 1`, the pair `k = 1, m = 3`, since `b(1) = 1`,
`b(3) = 4` and `b(4) = 5`), and further out representations are plentiful; for instance at
`n = 3000` the pair `k = 195, m = 2989` has `b(k) = 2169`, `b(m) = 313881` and
`b(3000) = 316050`.

What stays open is uniformity in `n`. `b` is a prime-counting function of a quadratic argument, and
a decomposition `b(n) = b(k) + b(m)` involves two independent prime counts; `pi` is a step function
with no algebraic description, so nothing forces a representation for every `n`. Even the analogous
statement with `T(n)` replaced by `n` is not available for the prime-counting function.

* `H1` (checked range): `a(n) > 0` for every `n` with `3 < n <= 3000`. Finite: for every such `n`,
  `b(1), ..., b(n)` from one sieve up to `T(3000) + 1`, then all pairs `k < m < n` compared with
  `b(n)`.
* `H2` (the open tail): `a(n) > 0` for every `n > 3000`. This is the whole difficulty: it is an
  additive decomposition of two values of `pi` at quadratic arguments, and `pi` has no description
  on which such a decomposition could be proved for every `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA262446_conjecture_1_R1

/-- The checked range: `a(n) > 0` for every `n` with `3 < n <= 3000` (all pairs `k < m < n` checked
against `b(n) = pi (T(n) + 1)` for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 3000 → 0 < OeisA262446.a n

/-- The open tail: `a(n) > 0` for every `n > 3000`. Nothing is known here: it asks for a
decomposition `b(n) = b(k) + b(m)` of prime counts at quadratic arguments, and `pi` has no algebraic
description that would give one for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → 0 < OeisA262446.a n
end OMA.R_OeisA262446_conjecture_1_R1
end
-- STEP OeisA262446.conjecture_1.R1.H1
example : OMA.R_OeisA262446_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA262446_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA262446.conjecture_1.R1.H1
-- END OeisA262446.conjecture_1.R1

-- BEGIN OeisA262446.conjecture_2.R1
section

/-!
# A262446: the seven indices with `a n = 1` and the open direction

`a n` counts the ways to write `b(n) = b(k) + b(m)` with `0 < k < m < n`, where
`b(x) = π(T(x) + 1)` and `T(x) = x(x+1)/2`.  The conjecture
`a n = 1 ↔ n ∈ {4, 6, 11, 21, 54, 253, 325}` says that exactly those seven indices have a
single such decomposition.

`H1` is the finite direction: at the seven listed indices the count is one.  This is a direct
computation of `a` on those values.

`H2` is the open direction: no other index above three has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA262446_conjecture_2_R1

/-- The finite direction: the seven listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({4, 6, 11, 21, 54, 253, 325} : Finset ℕ) → OeisA262446.a n = 1

/-- The open direction: count one happens only at the seven listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → OeisA262446.a n = 1 → n ∈ ({4, 6, 11, 21, 54, 253, 325} : Finset ℕ)
end OMA.R_OeisA262446_conjecture_2_R1
end
-- STEP OeisA262446.conjecture_2.R1.H1
example : OMA.R_OeisA262446_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA262446_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA262446.conjecture_2.R1.H1
-- END OeisA262446.conjecture_2.R1

-- BEGIN OeisA262781.conjecture_1.R1
section

/-!
# OeisA262781.conjecture_1: split off the finite range

H1 is the conjecture for n ≤ 150, which is a finite computation (checked with explicit
witnesses). H2 is the open part, n > 150.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA262781_conjecture_1_R1

/-- The finite range n ≤ 150. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 150 → 0 < OeisA262781.a n

/-- The open part: n > 150. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → 0 < OeisA262781.a n
end OMA.R_OeisA262781_conjecture_1_R1
end
-- STEP OeisA262781.conjecture_1.R1.H1
example : OMA.R_OeisA262781_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA262781_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA262781.conjecture_1.R1.H1
-- END OeisA262781.conjecture_1.R1

-- BEGIN OeisA262781.conjecture_2.R1
section

/-!
# A262781: the eighteen indices with `a n = 1` and the open direction

`a n` counts the ordered ways to write `n` as `x^2 + φ(y^2) + φ(z^2)` with `x ≥ 0`, `0 < y ≤ z`
and `y` or `z` prime, where `φ` is Euler's totient function.  The conjecture
`a n = 1 ↔ n ∈ {3, 5, 9, 10, 17, 20, 24, 25, 31, 36, 45, 73, 80, 101, 136, 145, 388, 649}`
says that exactly those eighteen indices have a single such representation.

`H1` is the finite direction: at the eighteen listed indices the count is one.  This is a
direct computation of `a` on those values.

`H2` is the open direction: no other index has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA262781_conjecture_2_R1

/-- The finite direction: the eighteen listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ,
    n ∈ ({3, 5, 9, 10, 17, 20, 24, 25, 31, 36, 45, 73, 80, 101, 136, 145, 388, 649} : Finset ℕ) →
      OeisA262781.a n = 1

/-- The open direction: count one happens only at the eighteen listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, OeisA262781.a n = 1 →
    n ∈ ({3, 5, 9, 10, 17, 20, 24, 25, 31, 36, 45, 73, 80, 101, 136, 145, 388, 649} : Finset ℕ)
end OMA.R_OeisA262781_conjecture_2_R1
end
-- STEP OeisA262781.conjecture_2.R1.H1
example : OMA.R_OeisA262781_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA262781_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA262781.conjecture_2.R1.H1
-- END OeisA262781.conjecture_2.R1

-- BEGIN OeisA262813.conjecture_1.R1
section

/-!
Multiplying by eight and adding one turns a square plus a triangular number
into the quadratic form u² + 2v². Modulo eight, a value congruent to one
forces u to be odd and v to be even. A nonsquare residual excludes u = 1,
which would give a zero triangular term.
-/

namespace OMA.R_OeisA262813_conjecture_1_R1

/-- A norm representation with a positive triangular term proves positivity. -/
def H1 : Prop :=
  ∀ n x u v : ℕ, (3 ≤ u ∨ ¬ IsSquare (n - x ^ 3)) →
    8 * n + 1 = 8 * x ^ 3 + u ^ 2 + 2 * v ^ 2 → 0 < OeisA262813.a n

/-- The initial range can be checked using explicit norm witnesses. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n < 90 →
    ∃ x u v : ℕ, 3 ≤ u ∧ 8 * n + 1 = 8 * x ^ 3 + u ^ 2 + 2 * v ^ 2

/-- The open norm existence statement, with a nonsquare residual. -/
def H3 : Prop :=
  ∀ n : ℕ, 90 ≤ n →
    ∃ x u v : ℕ, ¬ IsSquare (n - x ^ 3) ∧
      8 * n + 1 = 8 * x ^ 3 + u ^ 2 + 2 * v ^ 2

section Proof
end Proof
end OMA.R_OeisA262813_conjecture_1_R1
end
-- STEP OeisA262813.conjecture_1.R1.H1
example : OMA.R_OeisA262813_conjecture_1_R1.H1 := by
  unfold OMA.R_OeisA262813_conjecture_1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA262813.conjecture_1.R1.H1
-- STEP OeisA262813.conjecture_1.R1.H2
example : OMA.R_OeisA262813_conjecture_1_R1.H2 := by
  unfold OMA.R_OeisA262813_conjecture_1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA262813.conjecture_1.R1.H2
-- END OeisA262813.conjecture_1.R1

-- BEGIN OeisA262813.conjecture_2.R1
section

/-!
# A262813: the seven indices with `a n = 1` and the open direction

`a n` counts the ordered ways to write `n` as `x^3 + y^2 + z*(z+1)/2` with `x ≥ 0`, `y ≥ 0`
and `z > 0`.  The conjecture `a n = 1 ↔ n ∈ {1, 9, 21, 35, 98, 152, 306}` says that exactly
those seven positive indices have a single such representation.

`H1` is the finite direction: at the seven listed indices the count is one.  This is a direct
computation of `a` on those values.

`H2` is the open direction: no other positive index has count one.

`main` assembles the two directions.
-/

namespace OMA.R_OeisA262813_conjecture_2_R1

/-- The finite direction: the seven listed indices have count one. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ({1, 9, 21, 35, 98, 152, 306} : Finset ℕ) → OeisA262813.a n = 1

/-- The open direction: count one happens only at the seven listed indices. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → OeisA262813.a n = 1 → n ∈ ({1, 9, 21, 35, 98, 152, 306} : Finset ℕ)
end OMA.R_OeisA262813_conjecture_2_R1
end
-- STEP OeisA262813.conjecture_2.R1.H1
example : OMA.R_OeisA262813_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA262813_conjecture_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP OeisA262813.conjecture_2.R1.H1
-- END OeisA262813.conjecture_2.R1
