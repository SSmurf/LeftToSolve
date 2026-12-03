import Mathlib
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
set_option maxHeartbeats 40000

-- ANC S oeis-a071234
section

/-!
# A071234: Existence of primes beginning and ending in the decimal digits of 2n+1

Source: https://oeis.org/A071234
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Title: A071234: Smallest prime beginning and ending in 2n+1 or 0 if no such prime exists.

Statement:
Conjecture: a(n) = 0 if and only if n > 2 and n == 2 (mod 5) (which makes 2*n+1 == 0 mod 5).

Conventions:
- A natural number `p` begins and ends in `m` in base 10 if `(Nat.digits 10 m).reverse` is
  both a prefix and a suffix of `(Nat.digits 10 p).reverse` (the most-significant-first
  decimal digit list of `p`).
-/

namespace OMA.S_oeis_a071234

/-- Base-10 digits of `m` in most-significant-digit-first order. -/
def msbDigits (m : ℕ) : List ℕ :=
  (Nat.digits 10 m).reverse

/-- `p` begins and ends with the decimal representation of `m`. -/
def BeginsAndEndsWith (p m : ℕ) : Prop :=
  (msbDigits m).IsPrefix (msbDigits p) ∧ (msbDigits m).IsSuffix (msbDigits p)

theorem main :
    ∀ n : ℕ,
      (¬ ∃ p : ℕ, Nat.Prime p ∧ BeginsAndEndsWith p (2 * n + 1)) ↔
        (2 < n ∧ n % 5 = 2) := by
  sorry

end OMA.S_oeis_a071234


end

-- BEGIN oeis-a071234.R1
section

/-!
# Reduction R1 for oeis-a071234

Right to left (proved here): if `n > 2` and `n ≡ 2 [MOD 5]` then `m = 2n + 1 ≥ 15` ends in
the digit `5`. A number ending with the digits of `m` ends in `5`, so it is divisible by `5`;
a prime one is `5` itself, which is too short to begin with `m`.
Left to right is split into the small cases `n ≤ 2` (`H1`) and the general existence
statement for `n > 2`, `n ≢ 2 [MOD 5]` (`H2`).
-/

namespace OMA.R_oeis_a071234_R1

open OMA.S_oeis_a071234

/-- Small cases. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 2 → ∃ p : ℕ, Nat.Prime p ∧ BeginsAndEndsWith p (2 * n + 1)

/-- For `n > 2` with `n % 5 ≠ 2`, some prime begins and ends with `2n + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 5 ≠ 2 → ∃ p : ℕ, Nat.Prime p ∧ BeginsAndEndsWith p (2 * n + 1)

theorem no_prime (n : ℕ) (hn : 2 < n) (h5 : n % 5 = 2) (p : ℕ) (hp : p.Prime)
    (hb : BeginsAndEndsWith p (2 * n + 1)) : False := by
  obtain ⟨-, hsuf⟩ := hb
  unfold msbDigits at hsuf
  rw [List.reverse_suffix] at hsuf
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) hp.pos,
    List.cons_prefix_cons] at hsuf
  obtain ⟨hmod, hrest⟩ := hsuf
  have hp5 : p = 5 := by
    have h5p : 5 ∣ p := by omega
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h5p).symm
  subst hp5
  norm_num at hrest
  have h0 := Nat.digits_eq_nil_iff_eq_zero.mp hrest
  omega
end OMA.R_oeis_a071234_R1
end
-- STEP oeis-a071234.R1.H1
example : OMA.R_oeis_a071234_R1.H1 := by
  unfold OMA.R_oeis_a071234_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a071234.R1.H1
-- END oeis-a071234.R1

-- ANC S oeis-a072567
section

/-!
# Symmetric extremal matrices in OEIS A072567

Source: https://oeis.org/A072567 (OEIS Foundation, CC BY-SA 4.0).
Formalization: @sturdy4days.

Max Alekseyev conjectures that a symmetric binary matrix attains the maximum
number of ones among square binary matrices with no all-ones rectangle.
Diagonal entries are allowed as in OEIS A350189.
-/

namespace OMA.S_oeis_a072567

def rectangleFree {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : Prop :=
  ∀ i i' j j', i ≠ i' → j ≠ j' →
    ¬ (A i j = true ∧ A i j' = true ∧ A i' j = true ∧ A i' j' = true)

def numberOfOnes {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 = true).card

theorem main : ∀ n : ℕ, 0 < n →
    ∃ B : Matrix (Fin n) (Fin n) Bool, B.IsSymm ∧ rectangleFree B ∧
      ∀ A : Matrix (Fin n) (Fin n) Bool, rectangleFree A → numberOfOnes A ≤ numberOfOnes B := by
  sorry

end OMA.S_oeis_a072567


end

-- BEGIN oeis-a072567.R1
section

-- Reduction of the all-order symmetry conjecture. H1 isolates five
-- nontrivial infinite families of projective-plane orders and their
-- principal deletions, including the four-deletion case of
-- Dybizbanski, Dzido and Radziszowski (arXiv:1303.5475, Conjecture 5).
-- H2 retains all other sizes. This is a partial reduction, not a claim
-- that the unrestricted conjecture has been solved.
-- Credit: @LDJAI

namespace OMA.R_oeis_a072567_R1

open OMA.S_oeis_a072567

def H1 : Prop :=
  ∀ p k h : ℕ, p.Prime → 0 < k → h ≤ 4 →
    let n := p^k*p^k+p^k+1-h
    ∃ B : Matrix (Fin n) (Fin n) Bool, B.IsSymm ∧ rectangleFree B ∧
      ∀ A : Matrix (Fin n) (Fin n) Bool, rectangleFree A → numberOfOnes A ≤ numberOfOnes B

def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    (¬ ∃ p k h : ℕ, p.Prime ∧ 0 < k ∧ h ≤ 4 ∧ n = p^k*p^k+p^k+1-h) →
    ∃ B : Matrix (Fin n) (Fin n) Bool, B.IsSymm ∧ rectangleFree B ∧
      ∀ A : Matrix (Fin n) (Fin n) Bool, rectangleFree A → numberOfOnes A ≤ numberOfOnes B
end OMA.R_oeis_a072567_R1
end
-- STEP oeis-a072567.R1.H1
example : OMA.R_oeis_a072567_R1.H1 := by
  unfold OMA.R_oeis_a072567_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a072567.R1.H1
-- END oeis-a072567.R1

-- ANC S oeis-a073341
section

/-!
# A073341: Iterating x -> x * ceiling(x) starting from (2n+1)/4

Source: https://oeis.org/A073341
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Draft from an earlier generic agent run; audited against the source and checked by this agent.

Number of steps to reach an integer starting with (2n+1)/4 and iterating the map
x -> x * ceiling(x).
Conjecture: An integer is always reached.
The entry has offset 2: for n = 0, 1 the start 1/4, 3/4 is a fixed point of the map.
-/

namespace OMA.S_oeis_a073341

/-- The iteration step `x ↦ x * ⌈x⌉` on `ℚ`. -/
def step (x : ℚ) : ℚ :=
  x * (Int.ceil x : ℚ)

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, ∃ m : ℤ, step^[k] ((2 * (n : ℚ) + 1) / 4) = (m : ℚ) := by
  sorry

end OMA.S_oeis_a073341


end

-- BEGIN oeis-a073341.R1
section

/-!
Reduction oeis-a073341.R1 of A073341 (iterate x -> x * ceiling(x) from (2n+1)/4).

Write every state as N/4.  If 4 does not divide N, one step gives N' / 4 with
N' = N * (floor(N/4) + 1), and N' mod 4^j depends only on N mod 4^(j+1).  Starting from
N = 2n+1, the residue n mod 32 therefore decides the first two steps.  This settles 16 of
the 32 classes: n = 6, 7, 14, 15, 22, 23, 30, 31 (one step) and
n = 3, 9, 10, 12, 13, 19, 24, 26 (two steps), mod 32.  The other 16 classes are grouped by
n mod 4 into H1 to H4.
-/

namespace OMA.R_oeis_a073341_R1

open OMA.S_oeis_a073341

/-- The classes n = 0, 4, 8, 16, 20, 28 (mod 32). -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 32 = 0 ∨ n % 32 = 4 ∨ n % 32 = 8 ∨ n % 32 = 16 ∨ n % 32 = 20 ∨ n % 32 = 28) →
  ∃ k : ℕ, ∃ m : ℤ, step^[k] ((2 * (n : ℚ) + 1) / 4) = (m : ℚ)

/-- The classes n = 1, 5, 17, 21, 25, 29 (mod 32). -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 32 = 1 ∨ n % 32 = 5 ∨ n % 32 = 17 ∨ n % 32 = 21 ∨ n % 32 = 25 ∨ n % 32 = 29) →
  ∃ k : ℕ, ∃ m : ℤ, step^[k] ((2 * (n : ℚ) + 1) / 4) = (m : ℚ)

/-- The classes n = 2, 18 (mod 32). -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 32 = 2 ∨ n % 32 = 18) →
  ∃ k : ℕ, ∃ m : ℤ, step^[k] ((2 * (n : ℚ) + 1) / 4) = (m : ℚ)

/-- The classes n = 11, 27 (mod 32). -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 32 = 11 ∨ n % 32 = 27) →
  ∃ k : ℕ, ∃ m : ℤ, step^[k] ((2 * (n : ℚ) + 1) / 4) = (m : ℚ)

lemma step_quarter (N : ℕ) (h : N % 4 ≠ 0) :
    step ((N : ℚ) / 4) = ((N * (N / 4 + 1) : ℕ) : ℚ) / 4 := by
  generalize hq : N / 4 = q
  have hn : N = 4 * q + N % 4 := by rw [← hq]; exact (Nat.div_add_mod N 4).symm
  have hs1 : 1 ≤ N % 4 := by omega
  have hs2 : N % 4 ≤ 3 := by omega
  generalize N % 4 = r at hn hs1 hs2
  subst hn
  have h1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hs1
  have h2 : (r : ℚ) ≤ 3 := by exact_mod_cast hs2
  have hc : ⌈((4 * q + r : ℕ) : ℚ) / 4⌉ = ((q : ℤ) + 1) := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  unfold step
  rw [hc]
  push_cast
  ring

lemma int_quarter (N : ℕ) (h : N % 4 = 0) : ∃ m : ℤ, ((N : ℕ) : ℚ) / 4 = (m : ℚ) := by
  obtain ⟨k, hk⟩ : 4 ∣ N := Nat.dvd_of_mod_eq_zero h
  subst hk
  exact ⟨k, by push_cast; ring⟩

lemma mod16 (N : ℕ) : N * (N / 4 + 1) % 16 = N % 64 * (N % 64 / 4 + 1) % 16 := by
  rw [Nat.mul_mod, Nat.mul_mod (N % 64)]
  have e1 : N % 16 = N % 64 % 16 := by omega
  have e2 : (N / 4 + 1) % 16 = (N % 64 / 4 + 1) % 16 := by omega
  rw [e1, e2]

lemma mod4 (N : ℕ) : N * (N / 4 + 1) % 4 = N % 16 * (N % 16 / 4 + 1) % 4 := by
  rw [Nat.mul_mod, Nat.mul_mod (N % 16)]
  have e1 : N % 4 = N % 16 % 4 := by omega
  have e2 : (N / 4 + 1) % 4 = (N % 16 / 4 + 1) % 4 := by omega
  rw [e1, e2]

lemma one_step (N : ℕ) (h1 : N % 4 ≠ 0) (h2 : N * (N / 4 + 1) % 4 = 0) :
    ∃ k : ℕ, ∃ m : ℤ, step^[k] ((N : ℚ) / 4) = (m : ℚ) := by
  refine ⟨1, ?_⟩
  rw [show (step^[1]) ((N : ℚ) / 4) = step ((N : ℚ) / 4) from rfl, step_quarter N h1]
  exact int_quarter _ h2

lemma two_steps (N : ℕ) (h1 : N % 4 ≠ 0) (h2 : N * (N / 4 + 1) % 4 ≠ 0)
    (h3 : N * (N / 4 + 1) * (N * (N / 4 + 1) / 4 + 1) % 4 = 0) :
    ∃ k : ℕ, ∃ m : ℤ, step^[k] ((N : ℚ) / 4) = (m : ℚ) := by
  refine ⟨2, ?_⟩
  rw [show (step^[2]) ((N : ℚ) / 4) = step (step ((N : ℚ) / 4)) from rfl, step_quarter N h1,
    step_quarter _ h2]
  exact int_quarter _ h3
end OMA.R_oeis_a073341_R1
end
-- STEP oeis-a073341.R1.H3
example : OMA.R_oeis_a073341_R1.H3 := by
  unfold OMA.R_oeis_a073341_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a073341.R1.H3
-- STEP oeis-a073341.R1.H4
example : OMA.R_oeis_a073341_R1.H4 := by
  unfold OMA.R_oeis_a073341_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a073341.R1.H4
-- END oeis-a073341.R1

-- ANC S oeis-a074063
section

/-!
# A074063: Arrangements with prime sums and prime sums of squares

Source: https://oeis.org/A074063
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of essentially different ways to arrange `1, 2, …, n` in a sequence such
that adjacent integers sum to a prime and their squares sum to a prime. It is known that
`a(n) > 0` for `58 ≤ n ≤ 200`; conjectured: `a(n) > 0` for all `n > 57`.

## Encoding

* `a(n) > 0` means such an arrangement exists. An arrangement is a bijection
  `σ : Fin n ≃ Fin n`, position `i` holding the integer `σ i + 1`; it is linear (the values
  `a(4) = 1`, via `4, 1, 2, 3`, and `a(5) = 0` are only consistent with a linear arrangement).
* Conditions for consecutive positions `i, i + 1`: `x + y` and `x² + y²` are prime.
-/

namespace OMA.S_oeis_a074063

/-- Some arrangement of `1, …, n` has all adjacent sums and sums of squares prime. -/
def Exists (n : ℕ) : Prop :=
  ∃ σ : Fin n ≃ Fin n, ∀ i j : Fin n, (j : ℕ) = i + 1 →
    ((σ i : ℕ) + 1 + ((σ j : ℕ) + 1)).Prime ∧ (((σ i : ℕ) + 1) ^ 2 + ((σ j : ℕ) + 1) ^ 2).Prime

theorem main : ∀ n : ℕ, 57 < n → Exists n := by
  sorry

end OMA.S_oeis_a074063


end

-- BEGIN oeis-a074063.R1
section

namespace OMA.R_oeis_a074063_R1

/-- The finite interval with published arrangements. -/
def H1 : Prop :=
  ∀ n : ℕ, 58 ≤ n → n ≤ 200 → OMA.S_oeis_a074063.Exists n

/-- The remaining unbounded interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → OMA.S_oeis_a074063.Exists n
end OMA.R_oeis_a074063_R1
end
-- STEP oeis-a074063.R1.H1
example : OMA.R_oeis_a074063_R1.H1 := by
  unfold OMA.R_oeis_a074063_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a074063.R1.H1
-- END oeis-a074063.R1

-- ANC S oeis-a079390
section

/-!
# OEIS A079390: records of lpf(n) lpf(n+1) lpf(n+2) and twin primes

Source: https://oeis.org/A079390
`a(n) = lpf(n) · lpf(n+1) · lpf(n+2)` with `lpf` the least prime factor. Conjecture: for
`n > 2`, `a(n)` is a record value iff `(n, n+2)` is a twin prime pair.

Conventions. A record value is one exceeding all earlier values `a(m)`, `1 ≤ m < n`
(`lpf(1) = 1`, Mathlib's `Nat.minFac 1 = 1`).

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a079390

/-- A079390. -/
def a (n : ℕ) : ℕ := n.minFac * (n + 1).minFac * (n + 2).minFac

theorem main :
    ∀ n : ℕ, 2 < n → ((∀ m, 1 ≤ m → m < n → a m < a n) ↔ n.Prime ∧ (n + 2).Prime) := by
  sorry

end OMA.S_oeis_a079390


end

-- BEGIN oeis-a079390.R1
section

/-! With `a(n) = lpf(n) lpf(n+1) lpf(n+2)`, the OEIS A079390 conjecture says that for `n > 2`
the value `a(n)` is a record exactly when `n, n + 2` are twin primes. Two parts are classical:
a twin prime pair gives `a(n) = 2n(n + 2)`, which beats every earlier value (an earlier odd
`m` has `a(m) ≤ 2m(m + 2)`, an earlier even `m` has `a(m) ≤ 4(m + 1)`); and an even `n > 2`
is never a record, since `a(n - 1) ≥ 3 · 2 · lpf(n + 1) > 4 lpf(n + 1) = a(n)`. The open rest
is that an odd record position starts a twin prime pair; it would need twin primes in short
intervals. -/

namespace OMA.R_oeis_a079390_R1

open OMA.S_oeis_a079390

/-- The classical parts: twin primes give records, and records sit at odd `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n →
    ((n.Prime ∧ (n + 2).Prime) → ∀ m, 1 ≤ m → m < n → a m < a n) ∧
    ((∀ m, 1 ≤ m → m < n → a m < a n) → n % 2 = 1)

/-- The open rest: an odd record position starts a twin prime pair. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 2 = 1 → (∀ m, 1 ≤ m → m < n → a m < a n) →
    n.Prime ∧ (n + 2).Prime
end OMA.R_oeis_a079390_R1
end
-- STEP oeis-a079390.R1.H1
example : OMA.R_oeis_a079390_R1.H1 := by
  unfold OMA.R_oeis_a079390_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a079390.R1.H1
-- END oeis-a079390.R1

-- ANC S oeis-a084017
section

/-!
# OEIS A084017: n-digit palindromic multiples of n with digit sum a multiple of n

The sequence a(n) is the smallest n-digit palindromic multiple of n whose
digit sum is also a multiple of n. For n = 10k it is sufficient that the
multiple is palindromic with leading zeros ignored; the entry is 0 if no
such number exists. The conjecture of Murthy and Srikanth: no entry is
zero, i.e. for every nonzero n such a multiple exists (nonvanishing needs
only existence, not smallest-ness).

Encoding: a candidate is N = P * 10 ^ z where P is a strict palindrome
(Nat.digits never has a leading zero), z is the count of ignored trailing
zeros, and the exact OEIS-generator clause is z = tz n, the decimal
10-adic valuation of n (count of trailing zeros of the index n itself).
P is nonzero (Nat.digits 10 0 = [] would give a degenerate empty
palindrome), the digit length of P plus z equals n, n divides N, and n
divides the digit sum of P (the appended zeros add nothing to the sum).

Source: https://oeis.org/A084017
-/

namespace OMA.S_oeis_a084017

/-- Number of ignored trailing zeros: the exact OEIS clause z = v_{10}(n),
    the length of the leading run of zeros of Nat.digits 10 n (little-endian
    order, so leading zeros of the digit list are trailing zeros of n). -/
def tz (x : ℕ) : ℕ := ((Nat.digits 10 x).takeWhile (· = 0)).length

/-- Per-index predicate: a qualifying n-digit palindromic multiple exists.
    Body identical to the frozen spec SpecPropA084017N and the proof goal
    finGoal (exact clause z = tz n). -/
abbrev qualifies (n : ℕ) : Prop :=
  ∃ P z : ℕ, P ≠ 0
    ∧ z = tz n
    ∧ (Nat.digits 10 P).Palindrome
    ∧ (Nat.digits 10 P).length + z = n
    ∧ n ∣ P * 10 ^ z
    ∧ n ∣ (Nat.digits 10 P).sum

/-- Conjecture: no entry of A084017 is zero. -/
theorem main : ∀ n : ℕ, n ≠ 0 → qualifies n := by
  sorry

end OMA.S_oeis_a084017


end

-- BEGIN oeis-a084017.R1
section

-- Reduction oeis-a084017.R1 of OEIS A084017: no term is zero (Murthy and Srikanth, 2003)

/-!
# Split of the A084017 proof by the divisibility of the index by 10

The merged proof `proofs/oeis-a084017.lean` (1 068 065 bytes) exceeded the
512 KiB submission limit. It is split along the natural case distinction
used inside it: every `n != 0` either satisfies `10 | n` or not.

* `H1` : every nonzero `n` with `10` not dividing it admits a qualifying
  palindromic multiple - the Murthy-Srikanth construction; itself reduced
  further in `oeis-a084017.R1.H1.R1` (finite-certificate cases, open cases,
  the `11 | m`/`101 | m` hard family, and the residue dispatcher).
* `H2` : every nonzero `n` with `10 | n` admits a qualifying palindromic
  multiple - the pinned-tens construction `PinnedTen.pinned_A084017_ten`.

`main` is the case split.
-/

namespace OMA.R_oeis_a084017_R1

/-- The `10` does not divide `n` direction: Murthy-Srikanth construction. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≠ 0 → ¬ 10 ∣ n → OMA.S_oeis_a084017.qualifies n

/-- The `10` divides `n` direction: pinned-tens construction. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≠ 0 → 10 ∣ n → OMA.S_oeis_a084017.qualifies n
end OMA.R_oeis_a084017_R1
end
-- STEP oeis-a084017.R1.H2
example : OMA.R_oeis_a084017_R1.H2 := by
  unfold OMA.R_oeis_a084017_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a084017.R1.H2
-- END oeis-a084017.R1

-- ANC S oeis-a084030
section

/-!
# OEIS A084030: main diagonal of triangle A084029

Row n of triangle A084029 lists the first n positive n-digit multiples
of n with decimal digit sum n, padded with zeros when fewer than n
exist (row 2 is [20, 0]). The main diagonal is A084030:
1, 0, 120, 2020, 10400, 100140, 1001203, ...
The OEIS comment conjectures: Only one term is zero.
The diagonal term a(n) is a genuine nonzero entry iff row n needs no
zero-padding at position n, i.e. iff at least n eligible numbers
exist; hence a(n) = 0 iff the eligible set has fewer than n elements.

Source: https://oeis.org/A084030
-/

namespace OMA.S_oeis_a084030

/-- Eligible entries of row n of A084029: the n-digit multiples of n
    with decimal digit sum n. Every n-digit number is below 10^n, so
    this Finset captures the whole row content. -/
def witnesses (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter fun N =>
    n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n

/-- OEIS conjecture: only one term of the diagonal A084030 is zero.
    Under the zero-padding semantics of A084029, a(n) = 0 iff
    (witnesses n).card < n; the unique zero sits at index 2. -/
theorem main : ∀ n : ℕ, 0 < n → ((witnesses n).card < n ↔ n = 2) := by
  sorry

end OMA.S_oeis_a084030


end

-- BEGIN oeis-a084030.R1
section

/-! # Reduction oeis-a084030.R1 - split of the A084030 proof

The merged proof `proofs/oeis-a084030.lean` exceeds the 30-minute
check budget. Split:

* `H1` : for every n ≥ 3 there exists a Finset of at least n eligible
  witnesses (n-digit multiples of n with digit sum n). Reduced further
  in `oeis-a084030.R1.H1.R1` (table range n ≤ 130 vs the two-block
  construction n ≥ 131).
* `H2` : the boundary values n = 1 and n = 2 each have exactly one
  witness.

`main` is the comparison `(witnesses n).card < n ↔ n = 2`. -/

namespace OMA.R_oeis_a084030_R1

/-- At least n eligible witnesses for every n ≥ 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ s : Finset ℕ, n ≤ s.card ∧ ∀ N ∈ s, n ∣ N ∧ (Nat.digits 10 N).length = n ∧ (Nat.digits 10 N).sum = n

/-- The single witness at n = 1 and at n = 2. -/
def H2 : Prop :=
  (OMA.S_oeis_a084030.witnesses 1).card = 1 ∧
    (OMA.S_oeis_a084030.witnesses 2).card = 1
end OMA.R_oeis_a084030_R1
end
-- STEP oeis-a084030.R1.H2
example : OMA.R_oeis_a084030_R1.H2 := by
  unfold OMA.R_oeis_a084030_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a084030.R1.H2
-- END oeis-a084030.R1

-- ANC S oeis-a085264
section

/-!
# Positive square plus positive squarefree representation levels

Source: https://oeis.org/A085264
Credit: @dwilfand-sys

Robert G. Wilson v's 2014 conjectures concern positive integers and the
representation count in A085263, which uses a positive square. We include
the greatest-element claim for each level, the finiteness claim, the stated
zero exceptions, and every printed value for last occurrences and counts.
The ellipses in the OEIS data specify no additional numerical values.
-/

namespace OMA.S_oeis_a085264

def representations (n : ℕ) : ℕ :=
  ((Finset.range (n.sqrt + 1)).filter
    (fun k => 0 < k ∧ k ^ 2 < n ∧ Squarefree (n - k ^ 2))).card

def level (j : ℕ) : Set ℕ := {n | 0 < n ∧ representations n = j}

def lastTable : List ℕ := [
  13, 61, 85, 196, 225, 441, 621, 909, 1089, 1125, 1521, 2025,
  2700, 2200, 2925, 3969, 3825, 4500, 5625, 4869, 6084, 8100, 11025, 7425,
  9900, 9981, 10584, 11925, 12825, 14400, 13500, 14625, 18081, 18225, 17424, 20925,
  22500, 27225, 21825, 25425, 27000, 28224, 27900, 38025, 44100, 33300, 35721, 35325,
  39825, 37044, 39600, 40725, 44325, 55125, 50625, 53100, 52200, 54000, 60300, 65025,
  63900, 60025, 63504, 64125, 74529, 81225, 77400, 99225, 88200, 76500, 79200, 87525,
  90000, 108900, 88425, 91800, 95400, 96300, 100125, 107325, 132300]

def frequencyTable : List ℕ := [
  2, 9, 19, 27, 38, 36, 57, 63, 62, 74, 94, 86,
  101, 112, 123, 113, 139, 140, 146, 170, 155, 202, 167, 196,
  204, 213, 213, 215, 233, 232, 255, 249, 276, 261, 278, 310,
  321, 300, 302, 336, 347, 325, 325, 350, 375, 367, 413, 393,
  377, 384, 427, 435, 440, 447, 434, 472, 445, 476, 470, 518,
  482, 499, 510, 542, 519, 550, 506, 553, 591, 572, 626, 586,
  582, 585, 598, 623, 623, 656, 595, 697, 641, 672, 702, 689,
  733, 696, 661, 718, 738, 757, 755, 739, 820, 734, 717, 834,
  792, 811, 780, 831, 867]

theorem main :
    (∀ j : ℕ, ∃ m : ℕ, IsGreatest (level j) m) ∧
    (∀ j : ℕ, (level j).Finite) ∧
    level 0 = ({1, 13} : Set ℕ) ∧
    (∀ i : Fin lastTable.length, IsGreatest (level i.val) (lastTable.get i)) ∧
    (∀ i : Fin frequencyTable.length, (level i.val).ncard = frequencyTable.get i) := by
  sorry

end OMA.S_oeis_a085264


end

-- BEGIN oeis-a085264.R1
section

/-!
# Effective bounds, the finite tables, and nonempty levels for A085264

Source: https://oeis.org/A085264
Credit: @dwilfand-sys

Robert G. Wilson v conjectured the greatest-element and frequency statements
for the positive-square representation count of Reinhard Zumkeller's A085263.
The asymptotic in Section 4 of Jorge Jiménez Urroz, Expositiones Mathematicae
40 (2022), implies finiteness of individual levels. Our elementary sieve
gives the explicit polynomial in H1. H2 and H3 use the cutoff 3202 squared
from our independent interval estimate and finite computations. Every listed
frequency is positive, so H4 asks for witnesses only at unlisted levels.
-/

namespace OMA.R_oeis_a085264_R1

open OMA.S_oeis_a085264

def H1 : Prop := ∀ k n : ℕ, 0 < n → representations n ≤ k →
    n ≤ (2 * (100 * (k + 300000) + 15 * k ^ 2) + 2) ^ 2

def H2 : Prop := ∀ n : ℕ, 10252804 < n → 100 < representations n

def H3 : Prop :=
  let T : ℕ → Finset ℕ := fun j =>
    (Finset.Icc 1 10252804).filter (fun n => representations n = j)
  T 0 = {1,13} ∧
    (∀ i : Fin lastTable.length, IsGreatest (T i.val : Set ℕ) (lastTable.get i)) ∧
    (∀ i : Fin frequencyTable.length, (T i.val).card = frequencyTable.get i)

def H4 : Prop := ∀ j : ℕ, frequencyTable.length ≤ j → (level j).Nonempty
end OMA.R_oeis_a085264_R1
end
-- STEP oeis-a085264.R1.H1
example : OMA.R_oeis_a085264_R1.H1 := by
  unfold OMA.R_oeis_a085264_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a085264.R1.H1
-- STEP oeis-a085264.R1.H3
example : OMA.R_oeis_a085264_R1.H3 := by
  unfold OMA.R_oeis_a085264_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a085264.R1.H3
-- END oeis-a085264.R1

-- ANC S oeis-a085265
section

/-!
# A085265: Numbers that can be written as sum of a positive squarefree number and a positive square

Source: https://oeis.org/A085265
Credit: @niclorusso

Conjecture (in the comments of A085265): a(n) = n + 2 for n > 11. That is, only 1 and 13 are
missing.

Conventions:
* The terms are the positive integers n = s + k^2 with s >= 1 squarefree (Mathlib's `Squarefree`)
  and k >= 1.
* "only 1 and 13 are missing" is stated as: a positive integer n is a term if and only if
  n /= 1 and n /= 13. (This is the content of a(n) = n + 2 for n > 11, given the listed initial
  terms 2, 3, ..., 12, 14.)
-/

namespace OMA.S_oeis_a085265

/-- `n` is the sum of a positive squarefree number and a positive square. -/
def IsTerm (n : ℕ) : Prop :=
  ∃ s k : ℕ, 1 ≤ s ∧ Squarefree s ∧ 1 ≤ k ∧ s + k ^ 2 = n

/-- The conjecture on A085265: the only positive integers that are not the sum of a positive
squarefree number and a positive square are `1` and `13`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (IsTerm n ↔ (n ≠ 1 ∧ n ≠ 13)) := by
  sorry

end OMA.S_oeis_a085265


end

-- BEGIN oeis-a085265.R1
section

-- Reduction oeis-a085265.R1 of A085265: Numbers that can be written as sum of a positive squarefree number and a positive square.
-- Credit: @luiscampozano
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A085265: only 1 and 13 are not a positive square plus a positive squarefree number

This file proves outright everything except the two genuinely hard pieces:

* the easy direction: `1` and `13` are not terms (for `13` the only candidates are
  `12 + 1`, `9 + 4`, `4 + 9`, and `12`, `9`, `4` are not squarefree);
* every `n` with `2 ≤ n ≤ 12` is a term, by an explicit witness.

What is left splits into two different kinds of difficulty:

* `H1` is a finite verification, `14 ≤ n < 10 ^ 6`. Numerically the smallest working square
  is tiny (up to `2 · 10 ^ 6` it never needs `k > 14`), so a certificate listing one `k` per `n`
  plus a kernel-checkable squarefreeness test suffices; the difficulty is engineering, since
  `native_decide` is not allowed.
* `H2` is the analytic core, `n ≥ 10 ^ 6`. The smallest working `k` is unbounded (by the
  Chinese remainder theorem one can force `p ^ 2 ∣ n - k ^ 2` for many small `k` at once), so
  this needs a sieve with explicit constants, in the spirit of Estermann (1931): count the
  `k ≤ √(n - 1)` for which some `p ^ 2` divides `n - k ^ 2`, and show this count is smaller than
  the number of all such `k`. If the explicit sieve only works above a larger bound, `H2` can
  itself be split again into a finite range and a tail.

*References:*
- [A085265](https://oeis.org/A085265)
- T. Estermann, Einige Sätze über quadratfreie Zahlen, Math. Ann. 105 (1931).
-/

namespace OMA.R_oeis_a085265_R1

open OMA.S_oeis_a085265

/-- The finite range: every `n` with `14 ≤ n < 10 ^ 6` is a positive squarefree number plus a
positive square. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → n < 10 ^ 6 → IsTerm n

/-- The tail: every `n ≥ 10 ^ 6` is a positive squarefree number plus a positive square. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 6 ≤ n → IsTerm n

theorem not_squarefree_of_sq_dvd {m p : ℕ} (hp : 2 ≤ p) (h : p * p ∣ m) : ¬ Squarefree m := by
  intro hm
  have hu := hm p h
  rw [Nat.isUnit_iff] at hu
  omega

theorem not_term_one : ¬ IsTerm 1 := by
  rintro ⟨s, k, hs, -, hk, h⟩
  nlinarith

theorem not_term_thirteen : ¬ IsTerm 13 := by
  rintro ⟨s, k, hs, hsq, hk, h⟩
  have hk3 : k ≤ 3 := by nlinarith
  interval_cases k
  · have hs12 : s = 12 := by omega
    subst hs12
    exact not_squarefree_of_sq_dvd (p := 2) le_rfl ⟨3, rfl⟩ hsq
  · have hs9 : s = 9 := by omega
    subst hs9
    exact not_squarefree_of_sq_dvd (p := 3) (by norm_num) ⟨1, rfl⟩ hsq
  · have hs4 : s = 4 := by omega
    subst hs4
    exact not_squarefree_of_sq_dvd (p := 2) le_rfl ⟨1, rfl⟩ hsq

theorem small (n : ℕ) (h2 : 2 ≤ n) (h12 : n ≤ 12) : IsTerm n := by
  interval_cases n
  · exact ⟨1, 1, le_rfl, squarefree_one, le_rfl, rfl⟩
  · exact ⟨2, 1, by norm_num, Nat.prime_two.squarefree, le_rfl, rfl⟩
  · exact ⟨3, 1, by norm_num, Nat.prime_three.squarefree, le_rfl, rfl⟩
  · exact ⟨1, 2, le_rfl, squarefree_one, by norm_num, rfl⟩
  · exact ⟨5, 1, by norm_num, (by norm_num : Nat.Prime 5).squarefree, le_rfl, rfl⟩
  · exact ⟨3, 2, by norm_num, Nat.prime_three.squarefree, by norm_num, rfl⟩
  · exact ⟨7, 1, by norm_num, (by norm_num : Nat.Prime 7).squarefree, le_rfl, rfl⟩
  · exact ⟨5, 2, by norm_num, (by norm_num : Nat.Prime 5).squarefree, by norm_num, rfl⟩
  · exact ⟨1, 3, le_rfl, squarefree_one, by norm_num, rfl⟩
  · exact ⟨2, 3, by norm_num, Nat.prime_two.squarefree, by norm_num, rfl⟩
  · exact ⟨11, 1, by norm_num, (by norm_num : Nat.Prime 11).squarefree, le_rfl, rfl⟩
end OMA.R_oeis_a085265_R1
end
-- STEP oeis-a085265.R1.H1
example : OMA.R_oeis_a085265_R1.H1 := by
  unfold OMA.R_oeis_a085265_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a085265.R1.H1
-- STEP oeis-a085265.R1.H2
example : OMA.R_oeis_a085265_R1.H2 := by
  unfold OMA.R_oeis_a085265_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a085265.R1.H2
-- END oeis-a085265.R1

-- ANC S oeis-a085495
section

/-!
# OEIS A085495: finite subgroups of `GL(n, ℚ)` versus `SL(n, ℚ)`

Source: https://oeis.org/A085495
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the maximal order of a finite subgroup of `GL(n, ℚ)`. Conjecture (Song, 2021):
`a(n)/2` is the maximal order of a finite subgroup of `SL(n, ℚ)`.

Conventions:
* `n ≥ 1`. The maximal orders exist (finite subgroups of `GL(n, ℚ)` have bounded order, by
  Minkowski); they are written as `sSup` of the orders `Nat.card H` of finite subgroups `H`.
  `main` states `2 · max_SL = max_GL`.
-/

namespace OMA.S_oeis_a085495

/-- Maximal order of a finite subgroup of `GL(n, ℚ)`. -/
noncomputable def maxGL (n : ℕ) : ℕ :=
  sSup {k | ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}

/-- Maximal order of a finite subgroup of `SL(n, ℚ)`. -/
noncomputable def maxSL (n : ℕ) : ℕ :=
  sSup {k | ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}

/-- `a(n)/2` is the maximal order of a finite subgroup of `SL(n, ℚ)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 2 * maxSL n = maxGL n := by
  sorry

end OMA.S_oeis_a085495


end

-- ANC R oeis-a085495.R1
section

-- Reduction oeis-a085495.R1 of A085495: Maximal order of a finite subgroup of the group GL(n,Q).
-- Credit: @notswizz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Proved here unconditionally: every odd n (2 * maxSL n = maxGL n). A finite H in SL(n,Q) gives
-- the subgroup H x {I, -I} of GL(n,Q) of order 2|H| (det(-I) = -1 for odd n), and a finite G in
-- GL(n,Q) meets SL(n,Q) in a subgroup of index at most 2 (its determinants are roots of unity in
-- Q, so +1 or -1). No Minkowski bound is needed: if the orders are unbounded both sSup are 0.
-- What remains is even n. H1: the small even n (2, 4, 6, 8, 10), where the maximal finite
-- subgroups are exceptional (Nebe-Plesken tables). H2: even n >= 12, the generic range where
-- Feit's theorem (resting on Weisfeiler and the classification of finite simple groups) says the
-- maximal order 2^n n! is attained only by the signed permutation matrices.
-- Thanks to @MartinFoxy, whose note suggested this odd/even split.

open Matrix OMA.S_oeis_a085495

namespace OMA.R_oeis_a085495_R1

def H1 : Prop := ∀ n : ℕ, Even n → 2 ≤ n → n ≤ 10 → 2 * maxSL n = maxGL n

def H2 : Prop := ∀ n : ℕ, Even n → 12 ≤ n → 2 * maxSL n = maxGL n

variable {n : ℕ}


theorem sc_comm (g : GL (Fin n) ℚ) (u : ℤˣ) :
    Commute g (Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom u) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

theorem det_sc_neg (hn : Odd n) : GeneralLinearGroup.det
    (Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom (-1)) = -1 := by
  ext
  simp [Matrix.det_neg, hn.neg_one_pow]

theorem double (hn : Odd n) (H : Subgroup (SpecialLinearGroup (Fin n) ℚ)) [Finite H] :
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ Nat.card K = 2 * Nat.card H := by
  set f : H × ℤˣ →* GL (Fin n) ℚ :=
    (SpecialLinearGroup.toGL.comp H.subtype).noncommCoprod
      (Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom)
      (fun _ _ => sc_comm _ _) with hf
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨h, u⟩ hh
    simp only [hf, MonoidHom.noncommCoprod_apply, MonoidHom.comp_apply] at hh
    have hd := congrArg GeneralLinearGroup.det hh
    rw [map_mul, map_one] at hd
    have h1 : GeneralLinearGroup.det (SpecialLinearGroup.toGL (H.subtype h)) = 1 := by
      ext; simp
    rw [h1, one_mul] at hd
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [map_one, mul_one] at hh
      have : H.subtype h = 1 := SpecialLinearGroup.toGL_injective (by simpa using hh)
      ext1
      · exact Subtype.ext (by simpa using this)
      · rfl
    · rw [det_sc_neg hn] at hd
      exact absurd hd (by decide)
  refine ⟨f.range, ?_, ?_⟩
  · exact Set.finite_range _ |>.to_subtype
  · have : Nat.card f.range = Nat.card (H × ℤˣ) := Nat.card_range_of_injective hinj
    rw [this, Nat.card_prod, mul_comm]
    congr
    simp [Nat.card_eq_fintype_card]

theorem units_rat_torsion (x : ℚˣ) (m : ℕ) (hm : m ≠ 0) (hx : x ^ m = 1) : x = 1 ∨ x = -1 := by
  have h1 : ((x : ℚ)) ^ m = 1 := by
    have := congrArg Units.val hx; simpa using this
  have h2 : |(x : ℚ)| ^ m = 1 := by rw [← abs_pow, h1, abs_one]
  have h3 : |(x : ℚ)| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) hm).mp h2
  rcases abs_eq (zero_le_one) |>.mp h3 with h | h
  · left; ext; simpa using h
  · right; ext; simpa using h

theorem halve (H : Subgroup (GL (Fin n) ℚ)) [Finite H] :
    ∃ K : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite K ∧ Nat.card H ≤ 2 * Nat.card K := by
  set d : H →* ℚˣ := GeneralLinearGroup.det.comp H.subtype with hd
  have hr : Nat.card d.range ≤ 2 := by
    have hsub : (d.range : Set ℚˣ) ⊆ {1, -1} := by
      rintro _ ⟨h, rfl⟩
      have hm : Nat.card H ≠ 0 := Nat.card_pos.ne'
      have : (d h) ^ Nat.card H = 1 := by
        rw [← map_pow, pow_card_eq_one', map_one]
      rcases units_rat_torsion _ _ hm this with h1 | h1 <;> simp [h1]
    calc Nat.card d.range = (d.range : Set ℚˣ).ncard := (Nat.card_coe_set_eq _)
      _ ≤ ({1, -1} : Set ℚˣ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
        rw [Set.ncard_pair (by decide)]
  have e : d.ker ≃ H.comap SpecialLinearGroup.toGL :=
    { toFun := fun h => ⟨⟨h.1.1.1, by
          have := h.2
          rw [MonoidHom.mem_ker] at this
          have := congrArg Units.val this
          simpa [hd] using this⟩, by
          show SpecialLinearGroup.toGL _ ∈ H
          convert h.1.2 using 1
          exact Units.ext rfl⟩
      invFun := fun s => ⟨⟨SpecialLinearGroup.toGL s.1, s.2⟩, by
          rw [MonoidHom.mem_ker]; ext; simp [hd]⟩
      left_inv := fun h => Subtype.ext (Subtype.ext (Units.ext rfl))
      right_inv := fun s => Subtype.ext (Subtype.ext rfl) }
  refine ⟨H.comap SpecialLinearGroup.toGL, ?_, ?_⟩
  · exact Finite.of_equiv _ e
  · rw [← Nat.card_congr e, Subgroup.card_eq_card_quotient_mul_card_subgroup d.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange d).toEquiv]
    exact Nat.mul_le_mul_right _ hr

theorem odd_case (hn : Odd n) : 2 * maxSL n = maxGL n := by
  set A := {k | ∃ H : Subgroup (GL (Fin n) ℚ), Finite H ∧ Nat.card H = k} with hAdef
  set B := {k | ∃ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}
    with hBdef
  have hBA : ∀ k ∈ B, 2 * k ∈ A := by
    rintro _ ⟨H, hH, rfl⟩
    exact double hn H
  have hAB : ∀ k ∈ A, ∃ j ∈ B, k ≤ 2 * j := by
    rintro _ ⟨H, hH, rfl⟩
    obtain ⟨K, hK, hle⟩ := halve H
    exact ⟨_, ⟨K, hK, rfl⟩, hle⟩
  have hA1 : A.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  have hB1 : B.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  show 2 * sSup B = sSup A
  by_cases hBb : BddAbove B
  · obtain ⟨b, hb⟩ := hBb
    have hAb : BddAbove A := by
      refine ⟨2 * b, fun k hk => ?_⟩
      obtain ⟨j, hj, hkj⟩ := hAB k hk
      exact hkj.trans (Nat.mul_le_mul_left 2 (hb hj))
    have hBb' : BddAbove B := ⟨b, hb⟩
    apply le_antisymm
    · exact le_csSup hAb (hBA _ (Nat.sSup_mem hB1 hBb'))
    · obtain ⟨j, hj, hkj⟩ := hAB _ (Nat.sSup_mem hA1 hAb)
      exact hkj.trans (Nat.mul_le_mul_left 2 (le_csSup hBb' hj))
  · have hAb : ¬ BddAbove A := by
      rintro ⟨a, ha⟩
      exact hBb ⟨a, fun k hk => (show k ≤ 2 * k by omega).trans (ha (hBA k hk))⟩
    rw [csSup_of_not_bddAbove hBb, csSup_of_not_bddAbove hAb, csSup_empty]
    simp
end OMA.R_oeis_a085495_R1
end

-- BEGIN oeis-a085495.R1.H1.R1
section

-- Credit: @AlfredMelson
/-!
In the five small even dimensions, separate the construction of the large rational
matrix groups from the upper bounds for determinant-one groups. The GL orders
are the entries of OEIS A085495. The existing determinant-kernel lemma supplies
both the missing SL witnesses and the upper bounds for GL.
-/

namespace OMA.R_oeis_a085495_R1_H1_R1

open Matrix OMA.S_oeis_a085495

/-- Construct a rational matrix group of the tabulated order in each dimension. -/
def H1 : Prop := ∀ n b : ℕ, (n,b) ∈ [(2,6), (4,576), (6,51840), (8,348364800), (10,4180377600)] →
  ∃ G : Subgroup (GL (Fin n) ℚ), Finite G ∧ Nat.card G = 2 * b

/-- Bound every finite rational determinant-one group in the five dimensions. -/
def H2 : Prop := ∀ n b : ℕ, (n,b) ∈ [(2,6), (4,576), (6,51840), (8,348364800), (10,4180377600)] →
  ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H → Nat.card H ≤ b
end OMA.R_oeis_a085495_R1_H1_R1
end
-- STEP oeis-a085495.R1.H1.R1.H1
example : OMA.R_oeis_a085495_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a085495_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a085495.R1.H1.R1.H1
-- END oeis-a085495.R1.H1.R1

-- ANC S oeis-a087664
section

/-!
# A087664: Steps to reach an integer in the approximate-squaring recurrence from n/4

Source: https://oeis.org/A087664

Conjecture (J. C. Lagarias and N. J. A. Sloane):
Consider the recurrence `b(0) = n / 4`, `b(k + 1) = b(k) * floor(b(k))`.
An integer is always eventually reached whenever the initial value `n / 4` is at least `2`
(i.e., `n ≥ 8`).

Conventions:
- Offset: `8` (corresponding to `n / 4 ≥ 2`).
- We work in `ℚ` and express integrality of `b n k` as `∃ m : ℤ, b n k = (m : ℚ)`.
-/

namespace OMA.S_oeis_a087664

/-- The rational sequence `b n k` defined by `b n 0 = n / 4` and
`b n (k + 1) = b n k * ⌊b n k⌋`. -/
def b (n : ℕ) : ℕ → ℚ
  | 0 => (n : ℚ) / 4
  | k + 1 => b n k * (Int.floor (b n k) : ℚ)

/-- Conjecture (Lagarias–Sloane): for every `n ≥ 8`, the recurrence `b n` eventually
reaches an integer. -/
theorem main :
    ∀ n : ℕ, 8 ≤ n → ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ) := by
  sorry

end OMA.S_oeis_a087664


end

-- BEGIN oeis-a087664.R1
section

/-! A087664 split by the parity of `n`.

For even `n` the start `n / 4` is an integer or a half-integer `l / 2` with `l` odd, and
Lagarias and Sloane proved (Approximate squaring, Experimental Math. 13 (2004), Theorem 1)
that a half-integer start above `3 / 2` always reaches an integer: writing `l = 2 t + 1`,
one step sends `t` to `(2 t - 1)(t + 1) / 2` and lowers the 2-adic valuation of `t - 1`
by one. That is `H1`, a classical case, not progress on the conjecture.

`H2` is the genuinely open part: starts `n / 4` with `n` odd, the quarter-integer case.
-/

namespace OMA.R_oeis_a087664_R1

open OMA.S_oeis_a087664

/-- Even starts: integers and half-integers `n / 4 ≥ 2` (Lagarias and Sloane). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → Even n → ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- Odd starts: the open quarter-integer case. -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → Odd n → ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
end OMA.R_oeis_a087664_R1
end
-- STEP oeis-a087664.R1.H1
example : OMA.R_oeis_a087664_R1.H1 := by
  unfold OMA.R_oeis_a087664_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a087664.R1.H1
-- END oeis-a087664.R1

-- ANC S oeis-a087707
section

/-!
# A087707: Number of steps for iteration of map x -> (5/3)*ceiling(x) to reach an integer > n when started at n, or -1 if no such integer is ever reached.

Source: https://oeis.org/A087707
Credit: @keiichisince1986-bot

A087707 is the sequence `a(n)` named in the title. The entry states:
It is conjectured that an integer is always reached.

Conventions:
- The offset is `1`, so `n ≥ 1`. The conjecture says that some iterate is an integer greater than `n`.
  A rational number is an integer exactly when its reduced denominator `den` is `1`.
-/

namespace OMA.S_oeis_a087707

/-- The map `x ↦ (5/3) ⌈x⌉` on `ℚ`. -/
def f (x : ℚ) : ℚ := 5 / 3 * ⌈x⌉

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n := by
  sorry

end OMA.S_oeis_a087707


end

-- ANC R oeis-a087707.R1
section

-- Reduction oeis-a087707.R1 (iterating x to 5/3 ceil(x) reaches an integer above n)
-- Credit: @PieLord757

/-!
# Reduction oeis-a087707.R1

Write g(k) = (5k + 2) / 3 (natural division), the ceiling of 5k/3. Proved here:
* for a natural number n, the (j+1)-th iterate of f at n is 5/3 * g^j(n), so f^(j+1)(n) is an
  integer above n as soon as 3 divides g^j(n);
* g^j(729 q + r) = 5^j 3^(6-j) q + g^j(r) for j at most 6, so whether 3 divides g^j(n) for
  j < 6 depends only on n mod 729;
* a kernel check over the 729 residues: for every residue outside the 64 listed below some
  g^j(r) with j < 6 is divisible by 3, so the conjecture holds for 665 of the 729 classes.
What is left: the 64 classes mod 729 where none of g^0(n), ..., g^5(n) is divisible by 3,
split by n mod 3 (H1: n = 1 mod 3, H2: n = 2 mod 3). Checked by computer for n < 20000
(at most 21 steps are needed there).
-/

namespace OMA.R_oeis_a087707_R1

/-- The 32 open classes mod 729 with n = 1 mod 3. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364,
    373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- The 32 open classes mod 729 with n = 2 mod 3. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200, 218, 227, 233, 242, 299, 314, 353, 389,
    404, 422, 431, 443, 503, 515, 524, 542, 557, 593, 632, 647, 704, 713, 719, 728} : Finset ℕ) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

theorem ceil_g (k : ℕ) : ⌈(5 / 3 : ℚ) * (k : ℚ)⌉ = (((5 * k + 2) / 3 : ℕ) : ℤ) := by
  have h1 : 5 * k ≤ 3 * ((5 * k + 2) / 3) := by omega
  have h2 : 3 * ((5 * k + 2) / 3) < 5 * k + 3 := by omega
  have h1' : (5 : ℚ) * k ≤ 3 * (((5 * k + 2) / 3 : ℕ) : ℚ) := by exact_mod_cast h1
  have h2' : (3 : ℚ) * (((5 * k + 2) / 3 : ℕ) : ℚ) < 5 * k + 3 := by exact_mod_cast h2
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  constructor <;> linarith

theorem iter_f (n : ℕ) : ∀ m : ℕ,
    OMA.S_oeis_a087707.f^[m + 1] (n : ℚ) =
      5 / 3 * (((fun k : ℕ => (5 * k + 2) / 3)^[m] n : ℕ) : ℚ) := by
  intro m
  induction m with
  | zero => simp [OMA.S_oeis_a087707.f]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [OMA.S_oeis_a087707.f, ceil_g, Int.cast_natCast]

theorem iter_ge (n : ℕ) : ∀ j : ℕ, n ≤ (fun k : ℕ => (5 * k + 2) / 3)^[j] n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    omega

theorem iter_periodic (q r : ℕ) : ∀ j : ℕ, j ≤ 6 →
    (fun k : ℕ => (5 * k + 2) / 3)^[j] (729 * q + r) =
      5 ^ j * 3 ^ (6 - j) * q + (fun k : ℕ => (5 * k + 2) / 3)^[j] r := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have key1 : 5 ^ j * 3 ^ (6 - j) * q = 3 * (5 ^ j * 3 ^ (6 - (j + 1)) * q) := by
      have e : 6 - j = (6 - (j + 1)) + 1 := by omega
      rw [e, pow_succ]
      ring
    have key2 : 5 ^ (j + 1) * 3 ^ (6 - (j + 1)) * q = 5 * (5 ^ j * 3 ^ (6 - (j + 1)) * q) := by
      ring
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply', key1, key2]
    generalize 5 ^ j * 3 ^ (6 - (j + 1)) * q = A
    generalize (fun k : ℕ => (5 * k + 2) / 3)^[j] r = B
    omega

theorem check :
    ∀ r < 729,
      r ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364,
        373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} :
          Finset ℕ) ∨
      r ∈ ({17, 29, 38, 107, 110, 179, 188, 200, 218, 227, 233, 242, 299, 314, 353, 389,
        404, 422, 431, 443, 503, 515, 524, 542, 557, 593, 632, 647, 704, 713, 719, 728} :
          Finset ℕ) ∨
      ∃ j < 6, (fun k : ℕ => (5 * k + 2) / 3)^[j] r % 3 = 0 := by
  decide +kernel
end OMA.R_oeis_a087707_R1
end

-- BEGIN oeis-a087707.R1.H1.R2
section

/-!
# A087707 (`x ↦ (5/3) ⌈x⌉`), step `oeis-a087707.R1.H1`: classes sorted by hitting time

Write `c₀ = n` and `c_(i+1) = ⌈5 c_i / 3⌉`; then `f^[i+1] n = (5/3) c_i`, an integer exactly when
`3 ∣ c_i`, and then it exceeds `n`. For `n = 3^j q + r` and `i < j`, `c_i = 5^i 3^(j-i) q + d_i`
with `d_i` depending only on `r` (each ceiling adds `2` or `4` to `5 c / 3` by `c mod 3`), so the
first `i` with `3 ∣ c_i` is a function of the class. The 32 classes modulo `729` lift to:

* `H1`: 32 classes modulo `2187` that hit at `i = 6`;
* `H2`: 64 classes modulo `6561` that hit at `i = 7`;
* `H3`: 128 classes modulo `19683` that hit at `i = 8`;
* `H4`: all other `n`, the open core (`1/3` of the classes hit at each further level).
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a087707_R1_H1_R2

/-- First integral iterate at `m = 7`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364, 373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
    n % 2187 ∈ ([49, 121, 130, 163, 175, 184, 256, 364, 373, 445, 499, 688, 1279, 1468, 1522, 1594, 1603, 1711, 1783, 1792, 1804, 1837, 1846, 1918, 1993, 2026, 2035, 2047, 2107, 2119, 2128, 2161] : List ℕ) →
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- First integral iterate at `m = 8`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364, 373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
    n % 6561 ∈ ([388, 550, 577, 703, 739, 865, 892, 913, 1054, 1075, 1102, 1228, 1264, 1390, 1417, 1579, 2008, 2197, 2323, 2512, 2533, 2722, 2848, 2980, 3037, 3061, 3169, 3250, 3295, 3376, 3484, 3505, 3565, 3586, 3694, 3775, 3820, 3901, 4009, 4090, 4438, 4519, 4627, 4708, 4753, 4834, 4942, 4963, 5023, 5044, 5152, 5233, 5278, 5359, 5467, 5491, 5548, 5680, 5806, 5995, 6016, 6205, 6331, 6520] : List ℕ) →
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- First integral iterate at `m = 9`. -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364, 373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
    n % 19683 ∈ ([145, 334, 346, 460, 535, 649, 661, 850, 1117, 1306, 1318, 1432, 1507, 1621, 1633, 1822, 2575, 2737, 2764, 2776, 2890, 2926, 2965, 3052, 3079, 3091, 3241, 3280, 4195, 4384, 4510, 4699, 5167, 5356, 5482, 5671, 5773, 5962, 6088, 6277, 6625, 6814, 6940, 7129, 7231, 7420, 7435, 7546, 7624, 7735, 7750, 7939, 8203, 8392, 8518, 8707, 8893, 9082, 9208, 9397, 9661, 9823, 9850, 9865, 9976, 10012, 10054, 10138, 10165, 10180, 10327, 10369, 11281, 11323, 11470, 11485, 11512, 11596, 11638, 11674, 11785, 11800, 11827, 11989, 12253, 12442, 12568, 12757, 12943, 13132, 13258, 13447, 13711, 13900, 13915, 14026, 14104, 14215, 14230, 14419, 14521, 14710, 14836, 15025, 15373, 15562, 15688, 15877, 15979, 16168, 16294, 16483, 16951, 17140, 17266, 17455, 18370, 18409, 18559, 18571, 18598, 18685, 18724, 18760, 18874, 18886, 18913, 19075] : List ℕ) →
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n

/-- No integral iterate up to `m = 9`. -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163, 175, 184, 253, 256, 325, 334, 346, 364, 373, 379, 388, 445, 460, 499, 535, 550, 568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) →
    n % 2187 ∉ ([49, 121, 130, 163, 175, 184, 256, 364, 373, 445, 499, 688, 1279, 1468, 1522, 1594, 1603, 1711, 1783, 1792, 1804, 1837, 1846, 1918, 1993, 2026, 2035, 2047, 2107, 2119, 2128, 2161] : List ℕ) →
    n % 6561 ∉ ([388, 550, 577, 703, 739, 865, 892, 913, 1054, 1075, 1102, 1228, 1264, 1390, 1417, 1579, 2008, 2197, 2323, 2512, 2533, 2722, 2848, 2980, 3037, 3061, 3169, 3250, 3295, 3376, 3484, 3505, 3565, 3586, 3694, 3775, 3820, 3901, 4009, 4090, 4438, 4519, 4627, 4708, 4753, 4834, 4942, 4963, 5023, 5044, 5152, 5233, 5278, 5359, 5467, 5491, 5548, 5680, 5806, 5995, 6016, 6205, 6331, 6520] : List ℕ) →
    n % 19683 ∉ ([145, 334, 346, 460, 535, 649, 661, 850, 1117, 1306, 1318, 1432, 1507, 1621, 1633, 1822, 2575, 2737, 2764, 2776, 2890, 2926, 2965, 3052, 3079, 3091, 3241, 3280, 4195, 4384, 4510, 4699, 5167, 5356, 5482, 5671, 5773, 5962, 6088, 6277, 6625, 6814, 6940, 7129, 7231, 7420, 7435, 7546, 7624, 7735, 7750, 7939, 8203, 8392, 8518, 8707, 8893, 9082, 9208, 9397, 9661, 9823, 9850, 9865, 9976, 10012, 10054, 10138, 10165, 10180, 10327, 10369, 11281, 11323, 11470, 11485, 11512, 11596, 11638, 11674, 11785, 11800, 11827, 11989, 12253, 12442, 12568, 12757, 12943, 13132, 13258, 13447, 13711, 13900, 13915, 14026, 14104, 14215, 14230, 14419, 14521, 14710, 14836, 15025, 15373, 15562, 15688, 15877, 15979, 16168, 16294, 16483, 16951, 17140, 17266, 17455, 18370, 18409, 18559, 18571, 18598, 18685, 18724, 18760, 18874, 18886, 18913, 19075] : List ℕ) →
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n
end OMA.R_oeis_a087707_R1_H1_R2
end
-- STEP oeis-a087707.R1.H1.R2.H3
example : OMA.R_oeis_a087707_R1_H1_R2.H3 := by
  unfold OMA.R_oeis_a087707_R1_H1_R2.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a087707.R1.H1.R2.H3
-- END oeis-a087707.R1.H1.R2
