import Mathlib
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
set_option maxHeartbeats 40000

-- ANC S oeis-a065515
section

/-!
# A065515: Number of prime powers ≤ n

Source: https://oeis.org/A065515
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of prime powers `≤ n`, counting `1 = p⁰` (offset `1`: `1, 2, 3, 4, 5, 5, …`).
Conjecture (Chayim Lowen, OEIS, 2015): `a(n) ≥ π(A069623(n)) + π(n) + 1`, where A069623(n) is the
number of perfect powers `≤ n` (counting `1`).

## Encoding

* Prime powers: `1` together with Mathlib's `IsPrimePow`. Perfect powers: `1` together with the
  numbers `m^k`, `m ≥ 2`, `k ≥ 2`.
* `π` is `Nat.primeCounting`. The statement is for all `n ≥ 1` (checked numerically for
  `n < 20000`).
-/

namespace OMA.S_oeis_a065515

/-- `a n`: number of prime powers (including `1`) in `[1, n]`. -/
def a (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun m => m = 1 ∨ IsPrimePow m).card

/-- `m` is a perfect power (including `1`). -/
def IsPerfectPower (m : ℕ) : Prop := m = 1 ∨ ∃ b k : ℕ, 2 ≤ b ∧ 2 ≤ k ∧ m = b ^ k

/-- A069623: number of perfect powers in `[1, n]`. -/
noncomputable def A069623 (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ IsPerfectPower m}

theorem main :
    ∀ n : ℕ, 1 ≤ n → Nat.primeCounting (A069623 n) + Nat.primeCounting n + 1 ≤ a n := by
  sorry

end OMA.S_oeis_a065515


end

-- BEGIN oeis-a065515.R1
section

/-! Distinct prime squares and prime cubes supply a reserve in addition to
all the primes and 1. It suffices to control the prime count at the number
of perfect powers using just the square and cube cutoffs. -/
namespace OMA.R_oeis_a065515_R1
open OMA.S_oeis_a065515
def H1 : Prop := ∀ n s c : ℕ, 1≤n → s^2≤n → c^3≤n →
  Nat.primeCounting n + Nat.primeCounting s + Nat.primeCounting c + 1 ≤ a n

def H2 : Prop := ∀ n : ℕ, 1≤n → ∃ s c : ℕ, s^2≤n ∧ c^3≤n ∧
  Nat.primeCounting (A069623 n) ≤ Nat.primeCounting s + Nat.primeCounting c
end OMA.R_oeis_a065515_R1
end
-- STEP oeis-a065515.R1.H1
example : OMA.R_oeis_a065515_R1.H1 := by
  unfold OMA.R_oeis_a065515_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a065515.R1.H1
-- END oeis-a065515.R1

-- ANC S oeis-a067129
section

/-!
# A067129: Numbers k such that sigma(k - 3) + sigma(k + 3) = sigma(2 * k)

Source: https://oeis.org/A067129

Conjecture (OEIS A067129):
Every integer `k ≥ 4` satisfying `σ(k - 3) + σ(k + 3) = σ(2 * k)` is odd.

Conventions:
- Offset: `1`; first terms: `5, 63, 99, 279, 355, 551, 561, 639, 1359, 1915, ...`.
- We require `4 ≤ k` so that `k - 3 ≥ 1` and `σ(k - 3)` is the sum of positive divisors
  of a positive integer.
-/

namespace OMA.S_oeis_a067129

/-- Sum of positive divisors `σ(n)` of `n : ℕ`. -/
def sigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- Membership predicate for OEIS A067129: `k ≥ 4` and `σ(k - 3) + σ(k + 3) = σ(2 * k)`. -/
def IsTerm (k : ℕ) : Prop :=
  4 ≤ k ∧ sigma (k - 3) + sigma (k + 3) = sigma (2 * k)

/-- Conjecture: all terms of OEIS A067129 are odd. -/
theorem main :
    ∀ k : ℕ, IsTerm k → Odd k := by
  sorry

end OMA.S_oeis_a067129


end

-- BEGIN oeis-a067129.R1
section

/-! A067129 split along the parity of `σ(2k)`.

An even term `k` has odd neighbours `k ± 3`. For odd `n`, `σ(n)` is odd exactly when `n` is a
square (pair each divisor `d` with `n / d`), and `σ(2^a u^2)` is odd for odd `u`. So when `k` is
an even square or twice a square (`k ≠ 4`), `σ(2k)` is odd while `k ± 3` are odd non-squares
(residues mod 8) with even `σ`: the equation fails by parity. That is `H1`, a classical parity
argument, not progress on the conjecture.

`H2` is the open rest: even `k` that is neither a square nor twice a square, where both sides
of the equation are even.
-/

namespace OMA.R_oeis_a067129_R1

open OMA.S_oeis_a067129

/-- Even squares and even twice-squares are never terms (parity of `σ`). -/
def H1 : Prop := ∀ k m : ℕ, Even k → (k = m ^ 2 ∨ k = 2 * m ^ 2) → ¬ IsTerm k

/-- The open rest: even `k` that is neither a square nor twice a square. -/
def H2 : Prop := ∀ k : ℕ, Even k → (∀ m : ℕ, k ≠ m ^ 2 ∧ k ≠ 2 * m ^ 2) → ¬ IsTerm k
end OMA.R_oeis_a067129_R1
end
-- STEP oeis-a067129.R1.H1
example : OMA.R_oeis_a067129_R1.H1 := by
  unfold OMA.R_oeis_a067129_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a067129.R1.H1
-- END oeis-a067129.R1

-- ANC S oeis-a070548
section

/-!
# Counts of positive and negative Möbius values (OEIS A070548)

Stefan Steinerberger's asymptotics, with explicit natural indices. The
two sign counts together count the squarefree integers. The middle statement
records the RH error bound in its eventual form for every positive epsilon.

Source: https://oeis.org/A070548 (OEIS Foundation, CC BY-SA 4.0)
Formalization: @DomTheDeveloper
-/

namespace OMA.S_oeis_a070548

noncomputable def countSign (s : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => ArithmeticFunction.moebius k = s)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => ((countSign 1 n : ℝ) + countSign (-1) n) / n)
      Filter.atTop (nhds (6 / Real.pi ^ 2)) ∧
    (RiemannHypothesis → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(countSign 1 n : ℝ) - countSign (-1) n| < (n : ℝ) ^ (1 / 2 + ε)) ∧
    Filter.Tendsto (fun n : ℕ => (countSign 1 n : ℝ) / n)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) := by
  sorry

end OMA.S_oeis_a070548


end

-- BEGIN oeis-a070548.R1
section

/-! Steinerberger's asymptotics for the counts of n <= x with Möbius value +1 and -1 (OEIS
A070548) have three parts. The first says that the two counts together, that is the number of
squarefree integers up to x, are asymptotic to (6 / pi^2) x; this is the classical theorem on the
density of the squarefree numbers and is provable from the identity
[n squarefree] = sum of mu(d) over d^2 | n and sum mu(d) / d^2 = 1 / zeta(2). The other two parts
are of a different order of difficulty: the bound for the difference of the two counts under the
Riemann hypothesis, and the statement that each sign has density 3 / pi^2, which is equivalent
to the prime number theorem. -/

namespace OMA.R_oeis_a070548_R1

open OMA.S_oeis_a070548

/-- The density of the squarefree numbers is 6 / pi^2. -/
def H1 : Prop :=
  Filter.Tendsto (fun n : ℕ => ((countSign 1 n : ℝ) + countSign (-1) n) / n)
    Filter.atTop (nhds (6 / Real.pi ^ 2))

/-- The Mertens-type parts: the conditional square-root bound and the density 3 / pi^2 of each
sign. -/
def H2 : Prop :=
  (RiemannHypothesis → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(countSign 1 n : ℝ) - countSign (-1) n| < (n : ℝ) ^ (1 / 2 + ε)) ∧
    Filter.Tendsto (fun n : ℕ => (countSign 1 n : ℝ) / n)
      Filter.atTop (nhds (3 / Real.pi ^ 2))
end OMA.R_oeis_a070548_R1
end
-- STEP oeis-a070548.R1.H1
example : OMA.R_oeis_a070548_R1.H1 := by
  unfold OMA.R_oeis_a070548_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP oeis-a070548.R1.H1
-- END oeis-a070548.R1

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
