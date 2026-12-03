import Mathlib
set_option maxHeartbeats 200000

-- BEGIN oeis-a093348

/-!
# A093348: A 5-fractal castle starting with 0.

Source: https://oeis.org/A093348 (conjecture by Charlie Neder, May 25 2019)

The sequence (offset 1) is defined in the entry by `a(1) = 0`, then
`a(n) = w(n) - a(n - w(n))` where `w(n) = 5^floor(log(n-1)/log(5))`, i.e. `w(n)` is the
largest power of 5 not exceeding `n - 1`; in Lean `floor(log(n-1)/log(5))` is `Nat.log 5 (n-1)`.
The terms are computed in `ℤ`.

Conjecture: a(n+1) = (n mod 2) + Sum_{k=0..infinity} (4*5^k*(floor(n/5^(k+1)) mod 2)),
for every `n >= 0` (so that `n + 1` runs over the offset range). The infinite sum is finite:
for `k >= n` one has `5^(k+1) > n`, so `floor(n/5^(k+1)) = 0` and the term vanishes; the sum is
therefore taken over `k < n + 1`.
-/

namespace OMA.S_oeis_a093348

/-- A093348: `a(1) = 0`, `a(n) = w(n) - a(n - w(n))` with `w(n) = 5^floor(log_5(n-1))`. -/
def a (n : ℕ) : ℤ :=
  if h : n ≤ 1 then 0 else 5 ^ Nat.log 5 (n - 1) - a (n - 5 ^ Nat.log 5 (n - 1))
decreasing_by
  have := Nat.one_le_pow (Nat.log 5 (n - 1)) 5 (by norm_num)
  omega

theorem main : ∀ n : ℕ,
    a (n + 1) = ((n % 2 + ∑ k ∈ Finset.range (n + 1), 4 * 5 ^ k * ((n / 5 ^ (k + 1)) % 2) : ℕ) : ℤ) := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093348

-- END oeis-a093348

-- BEGIN oeis-a093387

/-!
# A093387: a(n) = 2^(n-1) - binomial(n, floor(n/2)).

Source: https://oeis.org/A093387 (OEIS Foundation, CC BY-SA 4.0)
Credit: @OrangeHeadz

The OEIS entry has offset 1 and begins 0, 0, 1, 2, 6, 12, 29, 58, 130, 260, 562, ... Its formula
section contains the recurrence of R. J. Mathar (Nov 30 2012), which a later formula there calls
Mathar's conjecture:

  (n+1)*a(n) + 2*(-n-1)*a(n-1) + 4*(-n+2)*a(n-2) + 8*(n-2)*a(n-3) = 0.

Conventions.
* The sequence starts at `n = 1`, so the recurrence is stated for every `n ≥ 4`, the indices for
  which `a(n-1)`, `a(n-2)` and `a(n-3)` are terms of the sequence.
* It is stated as an equation in the integers; `n / 2` is the floor of `n/2`.
-/

namespace OMA.S_oeis_a093387

/-- A093387 (offset 1): `a n = 2^(n-1) - binomial(n, floor(n/2))`. -/
def a (n : ℕ) : ℤ := (2 : ℤ) ^ (n - 1) - (Nat.choose n (n / 2) : ℤ)

/-- Mathar's four-term recurrence for A093387. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 1) * a n + 2 * (-(n : ℤ) - 1) * a (n - 1) + 4 * (-(n : ℤ) + 2) * a (n - 2) +
      8 * ((n : ℤ) - 2) * a (n - 3) = 0 := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093387

-- END oeis-a093387

-- BEGIN oeis-a093454

/-!
# A093454: a(n) = floor((LCM of next n numbers)/n!).

Source: https://oeis.org/A093454
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

Conjecture: There are finitely many numbers of the form {LCM of next n numbers}/n!
which are not integers.
-/

namespace OMA.S_oeis_a093454

/-- The `n`-th block of consecutive positive integers (1-indexed):
`n*(n-1)/2 + 1, ..., n*(n+1)/2`. -/
def block (n : ℕ) : Finset ℕ :=
  Finset.Icc (n * (n - 1) / 2 + 1) (n * (n + 1) / 2)

/-- The least common multiple of the `n`-th block of `n` consecutive positive integers. -/
def blockLcm (n : ℕ) : ℕ :=
  (block n).lcm id

theorem main :
    {n : ℕ | 1 ≤ n ∧ ¬ (Nat.factorial n ∣ blockLcm n)}.Finite := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093454

-- END oeis-a093454

-- BEGIN oeis-a093456

namespace OMA.S_oeis_a093456

/-!
# OEIS A093456

Product of composite numbers among next n numbers, i.e., the product of all composite numbers
between n*(n-1)/2 + 1 and n*(n+1)/2 (inclusive), with empty product equal to 1.

OEIS Comment:
  Conjecture: There are finitely many numbers such that a(n) is not == 0 (mod a(n-1)).
-/

/-- A natural number `m` is composite if `m >= 2` and `m` is not prime. -/
def IsComposite (m : ℕ) : Prop :=
  2 ≤ m ∧ ¬ Nat.Prime m

instance (m : ℕ) : Decidable (IsComposite m) := by
  unfold IsComposite; infer_instance

/-- OEIS A093456 (`n >= 1`): product of all composite numbers in `[n*(n-1)/2 + 1, n*(n+1)/2]`. -/
def a093456 (n : ℕ) : ℕ :=
  ∏ m ∈ (Finset.Icc (n * (n - 1) / 2 + 1) (n * (n + 1) / 2)).filter IsComposite, m

/-- Conjecture (OEIS A093456): there are only finitely many `n >= 2` such that
`a(n-1)` does not divide `a(n)`. -/
theorem main :
    {n : ℕ | 2 ≤ n ∧ ¬ (a093456 (n - 1) ∣ a093456 n)}.Finite := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093456

-- END oeis-a093456

-- BEGIN oeis-a093511

/-!
# A093511: the prime-bookend construction for Rule 45
Source: https://oeis.org/A093511
Construction and code: https://oeis.org/history/view?seq=A093511&v=5
Credit: @rgoldman73-dev (Codex).

Bill McEachen's June 12, 2024 conjecture compares two increasing sequences
for every index n > 3. The cellular-automaton side applies a literal
Rule 45 bit table to the prime indicator at positions m-2,m-1,m.
This is Adorjan's one-sided convention (2004 paper, Section 5, Remark 8)
and the PARI program in the source. Nonpositive input positions have bit 0;
Nat subtraction and the non-primality of 0 implement this at m=1.
Only positive output positions are enumerated.

The other side starts with 1,3,5, as in the author's history code. For
consecutive primes p<q with p>=5, include both bookends p+1 and q+1.
When q=p+2 include the single interior term. Otherwise include the
interior terms except p+2 and q, which are adjacent to the bookends.
The existential predicate takes the union of these intervals, with
shared bookends counted once. This resolves the source's verbal
non-twin-bookend convention exactly as its two examples and code do.

Nat.nth lists each predicate's members in increasing order, starting at
index 0; using n-1 gives the source's one-based sequence convention.
-/

namespace OMA.S_oeis_a093511

def primeBit (n : ℕ) : ℕ := if n.Prime then 1 else 0
def cell (n : ℕ) : Prop :=
  Nat.testBit 45 (4 * primeBit (n - 2) + 2 * primeBit (n - 1) + primeBit n) = true
def transformed (n : ℕ) : Prop := 0 < n ∧ cell n
def consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime
def bookend (n : ℕ) : Prop :=
  ∃ p q : ℕ, 5 ≤ p ∧ consecutive p q ∧ p + 1 ≤ n ∧ n ≤ q + 1 ∧
    (q = p + 2 ∨ (n ≠ p + 2 ∧ n ≠ q))
def constructed (n : ℕ) : Prop := n = 1 ∨ n = 3 ∨ n = 5 ∨ bookend n
noncomputable def a (n : ℕ) : ℕ := Nat.nth transformed (n - 1)
noncomputable def b (n : ℕ) : ℕ := Nat.nth constructed (n - 1)

theorem main : ∀ n : ℕ, 3 < n → a n = b n := by
  (first
    | decide
    | (intros; rfl)
    | decide +kernel
    | (intros; decide))

end OMA.S_oeis_a093511

-- END oeis-a093511
