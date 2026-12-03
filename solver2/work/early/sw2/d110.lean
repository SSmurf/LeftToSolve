import Mathlib
import FormalConjectures.ErdosProblems.«463»
import FormalConjectures.ErdosProblems.«470»
import FormalConjectures.ErdosProblems.«473»
import FormalConjectures.ErdosProblems.«479»
import FormalConjectures.ErdosProblems.«483»
import Mathlib.Data.Nat.Periodic
set_option maxHeartbeats 40000

-- BEGIN Erdos463.erdos_463.R1
section

-- Reduction Erdos463.erdos_463.R1 of Erdős Problem 463
-- Credit: @Oceanswave

/-!
# Step-Function Synthesis & `f`-Elimination Reduction of Erdős Problem 463

Reduces Erdős Problem 463
(`∃ (f : ℕ → ℕ) (_ : Tendsto f atTop atTop), ∀ᶠ n in atTop, ∃ m, m.Composite ∧ n + f n < m ∧ m < n + m.minFac`)
into two exact, lossless components:
1. `H1`: **Step-Function Synthesis (`Nat.findGreatest`) & Divergence Bridge** — constructs an
   explicit monotone diverging function `f : ℕ → ℕ` from the uniform threshold sequence `N(K)` via
   `Nat.findGreatest (fun K => N K ≤ n) n`, proves `Tendsto f atTop atTop`, and verifies that
   `n + f n < m < n + m.minFac` holds for all `n ≥ N 0`.
2. `H2`: **Function-Free Threshold Core** — eliminates `∃ f : ℕ → ℕ`, `Tendsto`, and `Filter.atTop`
   completely: for every `K : ℕ`, there exists `N : ℕ` such that for all `n ≥ N`, there exists a
   composite `m` with `n + K < m` and `m < n + m.minFac`.
-/

namespace OMA.R_Erdos463_erdos_463_R1

open Filter

/-- Step-function synthesis (`Nat.findGreatest`) and divergence bridge: uniform threshold
existence of composite `m` with `n + K < m < n + m.minFac` implies `Erdos463.erdos_463`. -/
def H1 : Prop :=
  (∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, m.Composite ∧ n + K < m ∧ m < n + m.minFac) →
  ∃ (f : ℕ → ℕ) (_ : Tendsto f atTop atTop),
    ∀ᶠ n in atTop, ∃ m, m.Composite ∧ n + f n < m ∧ m < n + m.minFac

/-- Function-free threshold core: for every `K : ℕ`, there exists `N : ℕ` such that for all
`n ≥ N`, there exists a composite `m` with `n + K < m` and `m < n + m.minFac`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, m.Composite ∧ n + K < m ∧ m < n + m.minFac
end OMA.R_Erdos463_erdos_463_R1
end
-- STEP Erdos463.erdos_463.R1.H1
example : OMA.R_Erdos463_erdos_463_R1.H1 := by
  unfold OMA.R_Erdos463_erdos_463_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos463.erdos_463.R1.H1
-- END Erdos463.erdos_463.R1

-- BEGIN Erdos470.erdos_470.parts.i.R3
section

/-!
# Weisenberg high-abundancy reduction for Erdős Problem 470 — i

Credit: @Fd44fdg.

Desmond Weisenberg observed that any weird number `n` with abundancy index at least `4`
(i.e. `σ(n) ≥ 4n`) must have an odd weird divisor: writing `n = 2^k * m` with `m` odd,
multiplicativity of `σ` and `σ(2^k) = 2^(k+1) - 1 < 2^(k+1)` force `σ(m) > 2m`, so `m` is
abundant; since multiples of pseudoperfect numbers are pseudoperfect (`H1`), `m` cannot be
pseudoperfect either, hence `m` is an odd weird number.

- `H1` (provable lemma): every positive multiple of a pseudoperfect number is pseudoperfect.
- `H2` (open): there exists a (not necessarily odd) weird number with abundancy index at least `4`.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R3

open Finset

/-- Every positive multiple of a pseudoperfect number is pseudoperfect. -/
def H1 : Prop :=
  ∀ d n : ℕ, 0 < n → d ∣ n → d.Pseudoperfect → n.Pseudoperfect

/-- Existence of a (possibly even) weird number with abundancy index at least `4`. -/
def H2 : Prop :=
  ∃ n : ℕ, n.Weird ∧ (4 : ℚ) ≤ Erdos470.AbundancyIndex n

lemma sum_divisors_two_pow (k : ℕ) :
    (∑ d ∈ (2 ^ k).divisors, d) + 1 = 2 ^ (k + 1) := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega
end OMA.R_Erdos470_erdos_470_parts_i_R3
end
-- STEP Erdos470.erdos_470.parts.i.R3.H1
example : OMA.R_Erdos470_erdos_470_parts_i_R3.H1 := by
  unfold OMA.R_Erdos470_erdos_470_parts_i_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.parts.i.R3.H1
-- END Erdos470.erdos_470.parts.i.R3

-- BEGIN Erdos470.erdos_470.parts.ii.R1
section

-- Reduction Erdos470.erdos_470.parts.ii.R1 of Erdős Problem 470 — ii
-- Credit: @biondadave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Notation: for k : ℕ put X = 2^(k+2), p = X - a and q = X + b, two primes on either side of
-- the power of two X, and n = 2^k * p * q.
--
-- H1 (KNOWN, published): G. Melfi, On the conditional infiniteness of primitive weird numbers,
--    J. Number Theory 147 (2015), 508-514, Theorem 1, in a slightly sharpened form.  Melfi
--    assumes b + 3 < a < 2^((k-1)/2); his proof only needs b + 3 < a and a * (a + b) < X, the
--    condition used here.  The argument: the abundance of n is
--      sigma(n) - 2n = 2^(k+1) * (a - b - 3) + (a - 1) * (b + 1),
--    and a sum of distinct proper divisors of n below p * q has the form A0 + p * B + q * C with
--    A0 < 2^(k+1) (a sum of distinct powers of two); such sums with B + C = h all lie in
--    [h * p, h * q + 2^(k+1)), and the abundance falls strictly between the blocks
--    h = (a - b - 4) / 2 and h + 1, so n is abundant but not pseudoperfect.  The maximal proper
--    divisors n / 2, n / p, n / q are not abundant, hence no proper divisor is weird.
--    Checked numerically for every k <= 14 and b < 600 (459 instances, all primitive weird).
--    Examples: (k, a, b) = (6, 5, 1) gives 4128448 and (6, 15, 1) gives 3963968.
-- H2 (OPEN, the core of the problem): for infinitely many k there are such primes, i.e. a prime
--    q = X + b just above X and a prime p = X - a just below it, farther away (b + 3 < a), both
--    within about sqrt(X).  Melfi notes this follows from p_(n+1) - p_n < sqrt(p_n) / 10 for all
--    large n, so from the conjectures of Cramer or Gonek.  It is not known to follow from the
--    Riemann Hypothesis (gaps O(sqrt(p) * log p)) or from Baker-Harman-Pintz (gaps < p^0.525):
--    both miss by more than a constant factor, and only the special points X = 2^(k+2) count.

namespace OMA.R_Erdos470_erdos_470_parts_ii_R1

-- Melfi 2015, Theorem 1 (sharpened size condition): two primes 2^(k+2) - a and 2^(k+2) + b with
-- b + 3 < a and a * (a + b) < 2^(k+2) give the primitive weird number 2^k * p * q.
def H1 : Prop :=
  ∀ k a b : ℕ, b + 3 < a → a * (a + b) < 2 ^ (k + 2) → (2 ^ (k + 2) - a).Prime →
    (2 ^ (k + 2) + b).Prime →
    Erdos470.PrimitiveWeird (2 ^ k * (2 ^ (k + 2) - a) * (2 ^ (k + 2) + b))

-- For infinitely many k there are primes 2^(k+2) - a and 2^(k+2) + b as in H1.
def H2 : Prop :=
  ∀ N : ℕ, ∃ k a b : ℕ, N ≤ k ∧ b + 3 < a ∧ a * (a + b) < 2 ^ (k + 2) ∧
    (2 ^ (k + 2) - a).Prime ∧ (2 ^ (k + 2) + b).Prime
end OMA.R_Erdos470_erdos_470_parts_ii_R1
end
-- STEP Erdos470.erdos_470.parts.ii.R1.H1
example : OMA.R_Erdos470_erdos_470_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.parts.ii.R1.H1
-- END Erdos470.erdos_470.parts.ii.R1

-- BEGIN Erdos470.erdos_470.parts.ii.R2
section

-- Reduction Erdos470.erdos_470.parts.ii.R2 of Erdős Problem 470 — ii
-- Credit: @OrangeHeadz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A second route, independent of R1. R1 (Melfi 2015, Theorem 1) takes both primes next to 2 ^ (k + 2),
-- one on each side. Here p is ANY prime above N = 2 ^ (k + 1) and q is much larger, about N ^ 2 / (p - N).
-- Notation: n = 2 ^ k * p * q, A = (N - 1) * (p + 1) * (q + 1) = sigma(n), B = N * p * q = 2 * n,
-- so A - B = sigma(n) - 2 * n is the abundance of n.
--
-- H1 (provable; a criterion in the style of Kravitz and Melfi): n is abundant since A > B. A subset
-- of the proper divisors of n sums to n exactly when its complement sums to A - B. As A - B < q the
-- complement only uses divisors of 2 ^ k * p, whose subset sums are a + b * p with a < N < p, so
-- their residues mod p are below N; hence n is not pseudoperfect. Every proper divisor of n divides
-- n / 2, n / p or n / q, none of which is abundant because p, q > N.
-- First instances: (k, p, q) = (1, 5, 7), (2, 11, 19), (3, 29, 31), giving 70, 836, 7192.
-- Checked against brute force for every instance with k <= 5 (20 instances, all primitive weird).
--
-- H2 (OPEN): such triples exist for arbitrarily large k. It mentions neither weird numbers nor
-- divisor sums. A prime p a little above N always exists, so the difficulty sits in q: a prime in
-- the interval where 0 < A - B < q whose abundance has a large residue mod p. For fixed k only
-- finitely many triples qualify, so unbounded k is the same as infinitely many triples.

namespace OMA.R_Erdos470_erdos_470_parts_ii_R2

def H1 : Prop :=
  ∀ k p q : ℕ, p.Prime → q.Prime → 2 ^ (k + 1) < p → 2 ^ (k + 1) < q → p ≠ q →
    2 ^ (k + 1) * p * q < (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) →
    (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) < 2 ^ (k + 1) * p * q + q →
    2 ^ (k + 1) ≤ ((2 ^ (k + 1) - 1) * (p + 1) * (q + 1) - 2 ^ (k + 1) * p * q) % p →
    Erdos470.PrimitiveWeird (2 ^ k * p * q)

def H2 : Prop :=
  ∀ K : ℕ, ∃ k p q : ℕ, K ≤ k ∧ p.Prime ∧ q.Prime ∧
    2 ^ (k + 1) < p ∧ 2 ^ (k + 1) < q ∧ p ≠ q ∧
    2 ^ (k + 1) * p * q < (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) ∧
    (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) < 2 ^ (k + 1) * p * q + q ∧
    2 ^ (k + 1) ≤ ((2 ^ (k + 1) - 1) * (p + 1) * (q + 1) - 2 ^ (k + 1) * p * q) % p
end OMA.R_Erdos470_erdos_470_parts_ii_R2
end
-- STEP Erdos470.erdos_470.parts.ii.R2.H1
example : OMA.R_Erdos470_erdos_470_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos470_erdos_470_parts_ii_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.parts.ii.R2.H1
-- END Erdos470.erdos_470.parts.ii.R2

-- BEGIN Erdos470.erdos_470.parts.ii.R3
section

-- Reduction Erdos470.erdos_470.parts.ii.R3 of Erdős Problem 470 — ii
-- Credit: @hyprspacecoyote
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Primitive weird numbers `2^k p q`: the exact criterion and the existence question

Write `M = 2^(k+1)` and let `p ≠ q` be primes larger than `M`. The proper divisors of
`n = 2^k p q` are `2^i`, `2^i p`, `2^i q` (`i ≤ k`) and `2^i p q` (`i < k`); sums of distinct
`2^i` are exactly `0, …, M - 1`. With the excess `e = σ(n) - 2n = (M-1)(p+1)(q+1) - M p q`,
`n` is pseudoperfect iff `e` is a sum of distinct proper divisors, and since `e < p q` this means
`e = a + b p + c q` with `a, b, c < M`. Every proper divisor of `n` is deficient (as `p, q > M`).

* `H1` (elementary): if `n` is abundant and `e` avoids every block `[b p + c q, b p + c q + M)`
  with `b, c < M`, then `n` is primitive weird. Checked by brute force for all
  `n ≤ 1.5·10^6` of this shape: the criterion is exact there.
* `H2` (the open core): for infinitely many `k` such primes exist.

`H2` is implied by `R1.H2` (Melfi's configuration `2^(k+2) - a, 2^(k+2) + b`) and by `R2.H2`
(`e < q`, `e mod p ≥ M`), so it is the most permissive existence statement for this family.
Equivalently, with `s = p - M + 1` and `C = (M - 1)(p + 1)` one has `e = C - s q`, and the block
condition is a condition on `C mod q` together with finitely many side conditions; for fixed `p`
the admissible `q` are isolated integers of the shape `⌊(C - u) / t⌋` with `t ≥ s`.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3

/-- The exact (sufficient) criterion for `2^k p q` to be primitive weird. -/
def H1 : Prop :=
  ∀ k p q : ℕ, p.Prime → q.Prime → 2 ^ (k + 1) < p → 2 ^ (k + 1) < q → p ≠ q →
    2 ^ (k + 1) * p * q < (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) →
    (∀ b c : ℕ, b < 2 ^ (k + 1) → c < 2 ^ (k + 1) →
      ¬ (b * p + c * q ≤ (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) - 2 ^ (k + 1) * p * q ∧
        (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) - 2 ^ (k + 1) * p * q < b * p + c * q + 2 ^ (k + 1))) →
    Erdos470.PrimitiveWeird (2 ^ k * p * q)

/-- For infinitely many `k` there are primes `p ≠ q > 2^(k+1)` meeting the criterion. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k p q : ℕ, K ≤ k ∧ p.Prime ∧ q.Prime ∧ 2 ^ (k + 1) < p ∧ 2 ^ (k + 1) < q ∧ p ≠ q ∧
    2 ^ (k + 1) * p * q < (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) ∧
    (∀ b c : ℕ, b < 2 ^ (k + 1) → c < 2 ^ (k + 1) →
      ¬ (b * p + c * q ≤ (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) - 2 ^ (k + 1) * p * q ∧
        (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) - 2 ^ (k + 1) * p * q < b * p + c * q + 2 ^ (k + 1)))
end OMA.R_Erdos470_erdos_470_parts_ii_R3
end
-- STEP Erdos470.erdos_470.parts.ii.R3.H1
example : OMA.R_Erdos470_erdos_470_parts_ii_R3.H1 := by
  unfold OMA.R_Erdos470_erdos_470_parts_ii_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.parts.ii.R3.H1
-- END Erdos470.erdos_470.parts.ii.R3

-- BEGIN Erdos470.erdos_470.variants.odd_weird_prime_div.R1
section

/-!
Choose a least nondeficient divisor. A perfect divisor is immediately
pseudoperfect. Otherwise the divisor is primitive abundant, so the
classification and subset-sum checks of Liddy and Riedl apply.
Pseudoperfectness passes to positive multiples by scaling the subset.

For the large numerical bound, use a search by increasing primes and
split on a finite exponent when the product of the limiting geometric
factors reaches 2. In a terminal branch with primes bounded by 3^B and
fixed exponents bounded by K, the denominator of the limiting product
is bounded by 3^(B*(5*K+5)). Raising all free exponents to
B*(5*K+5)+4 leaves a smaller total geometric tail than that gap.
This gives a finite search without scanning the integers up to the bound.
-/

-- Credit: @dk8827

open Finset
open scoped BigOperators

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R1

private theorem pseudoperfect_of_dvd {m n : ℕ} (hn : 0 < n) (h : m ∣ n)
    (hm : m.Pseudoperfect) : n.Pseudoperfect := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨hm₀, s, hs, hsum⟩ := hm
  have ha : 0 < a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    simp [ha0] at hn
  let scale : ℕ ↪ ℕ :=
    ⟨fun d => d * a, fun _ _ h => Nat.eq_of_mul_eq_mul_right ha h⟩
  refine ⟨hn, s.map scale, ?_, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := mem_map.1 hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.1 (hs he)
    exact Nat.mem_properDivisors.2
      ⟨Nat.mul_dvd_mul_right hdvd a, Nat.mul_lt_mul_of_pos_right hlt ha⟩
  · rw [sum_map]
    change (∑ d ∈ s, d * a) = m * a
    rw [← sum_mul, hsum]

/-- The bound from enumerating odd primitive abundant numbers with at most five prime factors. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.Abundant → m.primeFactors.card ≤ 5 →
    (∀ d ∈ m.properDivisors, d.Deficient) →
    m ≤ 10 ^ 540879392320 ∧ ∀ p ∈ m.primeFactors, p ≤ 36550417

/-- The subset-sum check on the bounded primitive abundant numbers. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.Abundant → m.primeFactors.card ≤ 5 →
    (∀ d ∈ m.properDivisors, d.Deficient) → m ≤ 10 ^ 540879392320 →
    (∀ p ∈ m.primeFactors, p ≤ 36550417) → m.Pseudoperfect
end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R1
end
-- STEP Erdos470.erdos_470.variants.odd_weird_prime_div.R1.H1
example : OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.variants.odd_weird_prime_div.R1.H1
-- END Erdos470.erdos_470.variants.odd_weird_prime_div.R1

-- ANC R Erdos470.erdos_470.variants.odd_weird_prime_div.R2
section

/-!
An odd abundant number with at most five distinct prime factors must be
divisible by 3. If 3 occurs only once, it must also be divisible by 5.
This leaves two families of primitive abundant numbers for the subset-sum
part of the theorem of Liddy and Riedl. The least-divisor argument follows
the first reduction of this problem.

Credit: @LoopsGod
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2

open Finset

private lemma prime_power_sum_le {p : ℕ} (hp : 1 < p) (a : ℕ) {w : ℚ}
    (hw : (p : ℚ) ≤ w * (p - 1)) :
    (∑ j ∈ range (a + 1), (p : ℚ) ^ j) ≤ w * (p : ℚ) ^ a := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hp')).mp
  rw [geom_sum_mul, pow_succ]
  have h := mul_le_mul_of_nonneg_right hw (show 0 ≤ (p : ℚ) ^ a by positivity)
  linarith only [h]

/- Each prime contributes at most a baseline factor b, times a correction
for the primes in E. Missing exceptional primes can only decrease the bound. -/
private lemma abundancy_bound {n : ℕ} (hn : 0 < n) (hc : n.primeFactors.card ≤ 5)
    (b : ℚ) (hb : 1 ≤ b) (E : Finset ℕ) (c : ℕ → ℚ)
    (hcorr : ∀ p ∈ E, 1 ≤ c p)
    (hlocal : ∀ p ∈ n.primeFactors, (∑ j ∈ range (n.factorization p + 1), (p : ℚ) ^ j) ≤
      b * (if p ∈ E then c p else 1) * (p : ℚ) ^ n.factorization p) :
    n.abundancyIndex ≤ b ^ 5 * ∏ p ∈ E, c p := by
  have hs : (∑ d ∈ n.divisors, (d : ℚ)) =
      ∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p + 1), (p : ℚ) ^ j := by
    simpa only [Nat.cast_sum, Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun k : ℕ => (k : ℚ)) (Nat.sum_divisors hn.ne')
  have hnprod : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  have hsub : n.primeFactors.filter (· ∈ E) ⊆ E :=
    fun _ hp => (mem_filter.mp hp).2
  have hexc : (∏ p ∈ n.primeFactors, if p ∈ E then c p else 1) ≤ ∏ p ∈ E, c p := by
    rw [← prod_filter]
    exact prod_le_prod_of_subset_of_one_le hsub
      (fun p hp => (hcorr p (hsub hp)).trans' zero_le_one) (fun p hp _ => hcorr p hp)
  rw [Nat.abundancyIndex, div_le_iff₀ (show 0 < (n : ℚ) by exact_mod_cast hn)]
  push_cast
  calc
    _ = _ := hs
    _ ≤ ∏ p ∈ n.primeFactors,
        (b * (if p ∈ E then c p else 1) * (p : ℚ) ^ n.factorization p) :=
      prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity) hlocal
    _ = (b ^ n.primeFactors.card *
          (∏ p ∈ n.primeFactors, if p ∈ E then c p else 1)) * n := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, ← hnprod]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul (pow_le_pow_right₀ hb hc) hexc _ (by positivity)
      apply prod_nonneg
      intro p _
      split_ifs with h
      · exact (hcorr p h).trans' zero_le_one
      · norm_num

/-- With no prime factor 2 or 3, the two largest possible geometric
factors are 5/4 and 7/6. Each of the remaining factors is at most 11/10. -/
lemma three_dvd_of_odd_abundant {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card ≤ 5) : 3 ∣ n := by
  by_contra h3
  let E : Finset ℕ := {5, 7}
  let c : ℕ → ℚ := fun p => if p = 5 then 25 / 22 else 35 / 33
  have hsmall : ∀ p ∈ E, 1 ≤ c p := by
    intro p _
    dsimp [c]
    split <;> norm_num
  have h := abundancy_bound ho.pos hc (11 / 10) (by norm_num) E c hsmall (by
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    apply prime_power_sum_le hprime.one_lt
    by_cases h5 : p = 5
    · subst p; norm_num [E, c]
    by_cases h7 : p = 7
    · subst p; norm_num [E, c]
    have h2 : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hdvd
    have hn3 : p ≠ 3 := by rintro rfl; exact h3 hdvd
    have h11 : 11 ≤ p := by
      by_contra! hl
      interval_cases p <;> norm_num at *
    have h11' : (11 : ℚ) ≤ p := by exact_mod_cast h11
    simp [E, h5, h7]
    linarith)
  norm_num [E, c] at h
  linarith [Nat.abundant_iff_two_lt_abundancyIndex.mp ha]

/-- If 3 occurs only once, its divisor-sum factor is 4/3. Without 5 the
other four factors are bounded by 7/6, 11/10, 13/12 and 17/16. -/
lemma five_dvd_of_nine_not_dvd {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card ≤ 5) (h9 : ¬ 9 ∣ n) : 5 ∣ n := by
  by_contra h5
  let E : Finset ℕ := {3, 7, 11, 13}
  let c : ℕ → ℚ := fun p =>
    if p = 3 then 64 / 51 else if p = 7 then 56 / 51 else if p = 11 then 88 / 85 else 52 / 51
  have hsmall : ∀ p ∈ E, 1 ≤ c p := by
    intro p _
    dsimp [c]
    split_ifs <;> norm_num
  have h := abundancy_bound ho.pos hc (17 / 16) (by norm_num) E c hsmall (by
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    by_cases h3 : p = 3
    · subst p
      have hexp : n.factorization 3 = 1 := by
        have hpos := (Nat.Prime.pow_dvd_iff_le_factorization hprime ho.pos.ne' (k := 1)).mp
          (by simpa using hdvd)
        have hlt : ¬ 2 ≤ n.factorization 3 := fun h =>
          h9 ((hprime.pow_dvd_iff_le_factorization ho.pos.ne').mpr h)
        omega
      norm_num [hexp, E, c, sum_range_succ]
    apply prime_power_sum_le hprime.one_lt
    by_cases h7 : p = 7
    · subst p; norm_num [E, c]
    by_cases h11 : p = 11
    · subst p; norm_num [E, c]
    by_cases h13 : p = 13
    · subst p; norm_num [E, c]
    have h2 : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hdvd
    have hn5 : p ≠ 5 := by rintro rfl; exact h5 hdvd
    have h17 : 17 ≤ p := by
      by_contra! hl
      interval_cases p <;> norm_num at *
    have h17' : (17 : ℚ) ≤ p := by exact_mod_cast h17
    simp [E, h3, h7, h11, h13]
    linarith)
  norm_num [E, c] at h
  linarith [Nat.abundant_iff_two_lt_abundancyIndex.mp ha]

/-- Every odd abundant number with at most five distinct prime factors
is a multiple of 9 or 15. -/
theorem nine_or_fifteen_dvd {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card ≤ 5) : 9 ∣ n ∨ 15 ∣ n := by
  by_cases h9 : 9 ∣ n
  · exact Or.inl h9
  · exact Or.inr ((show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd
      (three_dvd_of_odd_abundant ho ha hc) (five_dvd_of_nine_not_dvd ho ha hc h9))

private lemma pseudoperfect_multiple {d n : ℕ} (hd : d ∣ n) (hn : 0 < n)
    (h : d.Pseudoperfect) : n.Pseudoperfect := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨_, s, hsub, hsum⟩ := h
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  let scale : ℕ ↪ ℕ := ⟨(· * k), fun _ _ h => Nat.eq_of_mul_eq_mul_right hk h⟩
  refine ⟨hn, s.map scale, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨had, halt⟩ := Nat.mem_properDivisors.mp (hsub ha)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right had k, Nat.mul_lt_mul_of_pos_right halt hk⟩
  · rw [sum_map]
    change (∑ a ∈ s, a * k) = d * k
    rw [← sum_mul, hsum]

/-- Odd primitive abundant multiples of 15 in which 3 occurs exactly once. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.Abundant → m.primeFactors.card ≤ 5 →
    (∀ d ∈ m.properDivisors, d.Deficient) → 15 ∣ m → ¬ 9 ∣ m → m.Pseudoperfect

/-- Odd primitive abundant multiples of 9. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.Abundant → m.primeFactors.card ≤ 5 →
    (∀ d ∈ m.properDivisors, d.Deficient) → 9 ∣ m → m.Pseudoperfect
end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2
end

-- BEGIN Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H1.R1
section

-- Reduction Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H1.R1
-- Credit: @Ciphore
-- Splits the multiples-of-15 leaf (3 occurring exactly once) by the presence of the prime 7.
-- When 7 divides m the number is a multiple of 105 with abundancy baseline
-- sigma(105)/105 = 192/105 already close to 2, so the remaining budget is tight and the
-- subset-sum structure must be near-exact; when 7 is absent the abundancy must come from
-- smaller witness primes (11, 13, ...) or higher exponents, giving a richer divisor lattice.
-- The two regimes have genuinely different arithmetic, matching the witness-prime logic of
-- the sibling reductions in this tree. Each H becomes its own step once this file is
-- accepted; proving both proves the step.

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H1_R1

/-- The seven-divisible core: multiples of 105. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.Abundant → m.primeFactors.card ≤ 5 →
    (∀ d ∈ m.properDivisors, d.Deficient) → 15 ∣ m → ¬ 9 ∣ m → 7 ∣ m → m.Pseudoperfect

/-- The seven-free core: multiples of 15 coprime to 7. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.Abundant → m.primeFactors.card ≤ 5 →
    (∀ d ∈ m.properDivisors, d.Deficient) → 15 ∣ m → ¬ 9 ∣ m → ¬ 7 ∣ m → m.Pseudoperfect
end OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H1_R1
end
-- STEP Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H1.R1.H1
example : OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H1.R1.H1
-- STEP Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H1.R1.H2
example : OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_prime_div_R2_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H1.R1.H2
-- END Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H1.R1

-- BEGIN Erdos470.erdos_470.variants.weird_pos_density.R1
section

/-!
# Density decomposition for Erdős Problem 470 (Benkoski–Erdős 1974)

Credit: @green-notes.
Decomposes `{n : ℕ | n.Weird}.HasPosDensity` into four independent steps following
Benkoski and Erdős (1974):
1. Abundant numbers have a natural density.
2. Pseudoperfect numbers have a natural density.
3. Perfect numbers have natural density zero.
4. Weird numbers have positive lower natural density.
-/

namespace OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1

open Filter

def H1 : Prop :=
  ∃ α : ℝ, {n : ℕ | n.Abundant}.HasDensity α

def H2 : Prop :=
  ∃ α : ℝ, {n : ℕ | n.Pseudoperfect}.HasDensity α

def H3 : Prop :=
  ({n : ℕ | 0 < n ∧ ∑ d ∈ n.properDivisors, d = n}).HasDensity 0

def H4 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in Filter.atTop, c ≤ {n : ℕ | n.Weird}.partialDensity Set.univ b

lemma hasDensity_sdiff {S T : Set ℕ} {α β : ℝ} (hST : T ⊆ S)
    (hS : S.HasDensity α) (hT : T.HasDensity β) : (S \ T).HasDensity (α - β) := by
  rw [Set.HasDensity] at hS hT ⊢
  have heq : ∀ b : ℕ, (S \ T).partialDensity Set.univ b =
      S.partialDensity Set.univ b - T.partialDensity Set.univ b := by
    intro b
    simp only [Set.partialDensity, Set.inter_univ]
    have hfinS : (S ∩ Set.Iio b).Finite := (Set.finite_Iio b).inter_of_right S
    have hfinT : (T ∩ Set.Iio b).Finite := (Set.finite_Iio b).inter_of_right T
    have hsub : T ∩ Set.Iio b ⊆ S ∩ Set.Iio b := Set.inter_subset_inter_left _ hST
    have hdiff : (S \ T) ∩ Set.Iio b = (S ∩ Set.Iio b) \ (T ∩ Set.Iio b) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [hdiff, Set.ncard_sdiff hsub hfinT]
    have hle : (T ∩ Set.Iio b).ncard ≤ (S ∩ Set.Iio b).ncard := Set.ncard_le_ncard hsub hfinS
    rw [Nat.cast_sub hle, sub_div]
  simp_rw [heq]
  exact hS.sub hT
end OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1
end
-- STEP Erdos470.erdos_470.variants.weird_pos_density.R1.H1
example : OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.variants.weird_pos_density.R1.H1
-- STEP Erdos470.erdos_470.variants.weird_pos_density.R1.H2
example : OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.variants.weird_pos_density.R1.H2
-- STEP Erdos470.erdos_470.variants.weird_pos_density.R1.H3
example : OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.variants.weird_pos_density.R1.H3
-- STEP Erdos470.erdos_470.variants.weird_pos_density.R1.H4
example : OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.variants.weird_pos_density.R1.H4
-- END Erdos470.erdos_470.variants.weird_pos_density.R1

-- BEGIN Erdos470.erdos_470.variants.weird_pos_density.R1.H1.R1
section

-- Credit: @marcusbuffett
-- Periodic counting follows the checked proof of Erdos697.density_exists.
namespace OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1_H1_R1
open Filter
open scoped Topology
private lemma periodic_hasDensity {p : ℕ → Prop} {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) :
    ∃ δ : ℝ, {n : ℕ | p n}.HasDensity δ := by
  classical
  let count := Nat.count p
  let density : ℝ := (count d : ℝ) / (d : ℝ)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdensity : 0 ≤ density := div_nonneg (Nat.cast_nonneg _) hd'.le
  have hdensity_le : density ≤ 1 := by
    apply (div_le_one hd').mpr
    exact_mod_cast Nat.count_le (p := p) (n := d)
  have hshift (n : ℕ) : Nat.count (fun i ↦ p (i + d)) n = count n := by
    change Nat.count (fun i ↦ p (i + d)) n = Nat.count p n
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp only [Finset.mem_filter, hp i]
  have hblocks (q r : ℕ) : count (q * d + r) = q * count d + count r := by
    induction q with
    | zero => simp
    | succ q ih =>
      change Nat.count p ((q + 1) * d + r) = (q + 1) * count d + count r
      rw [Nat.succ_mul, add_right_comm (q * d) d r, Nat.count_add', hshift]
      change count (q * d + r) + count d = (q + 1) * count d + count r
      rw [ih, Nat.succ_mul, add_right_comm]
  have hncard (n : ℕ) : ({m : ℕ | p m} ∩ Set.Iio n).ncard = count n := by
    rw [show {m : ℕ | p m} ∩ Set.Iio n =
        (↑((Finset.range n).filter p) : Set ℕ) by ext m; simp [and_comm],
      Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  have herr : ∀ᶠ n : ℕ in atTop, |(count n : ℝ) / (n : ℝ) - density| ≤ (d : ℝ) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let r := n % d
    let q := n / d
    have hsplit : q * d + r = n := by simpa [q, r, mul_comm] using Nat.div_add_mod n d
    have hcount : q * count d + count r = count n := (hblocks q r).symm.trans (congrArg count hsplit)
    have hsplit' : (q : ℝ) * (d : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hsplit
    have hcount' : (q : ℝ) * (count d : ℝ) + (count r : ℝ) = (count n : ℝ) := by
      exact_mod_cast hcount
    have hd_mul : (d : ℝ) * density = (count d : ℝ) :=
      mul_div_cancel₀ _ hd'.ne'
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn).bot_lt
    have hr : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt n hd).le
    have hcount_r : (count r : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.count_le (p := p)
    have herror : (count n : ℝ) / (n : ℝ) - density =
        ((count r : ℝ) - (r : ℝ) * density) / (n : ℝ) := by
      apply (eq_div_iff hn'.ne').mpr
      calc
        _ = (count n : ℝ) - (n : ℝ) * density := by field_simp
        _ = _ := by rw [← hcount', ← hsplit', add_mul, mul_assoc, hd_mul]; ring
    rw [herror, abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_left hdensity_le (Nat.cast_nonneg r)
      linarith [Nat.cast_nonneg (α := ℝ) (count r)]
    · have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hdensity
      linarith
  have ht : Tendsto (fun n : ℕ ↦ (count n : ℝ) / (n : ℝ) - density) atTop (𝓝 0) := by
    have hu := tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
    have hl : Tendsto (fun n : ℕ ↦ -((d : ℝ) / n)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hu.neg
    refine hl.squeeze' hu ?_ ?_
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).1
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).2
  refine ⟨density, ?_⟩
  simpa [Set.HasDensity, Set.partialDensity, hncard] using ht.add_const density

open Filter Set
open scoped Topology


def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ b : ℕ in atTop,
    {n : ℕ | δ ≤ |(n.abundancyIndex : ℝ) - ((n.gcd K.factorial).abundancyIndex : ℝ)|}.partialDensity univ b < ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ b : ℕ in atTop,
    {n : ℕ | |((n.gcd K.factorial).abundancyIndex : ℝ) - 2| ≤ δ}.partialDensity univ b < ε

private lemma union_bound {S A B : Set ℕ} (h : S ⊆ A ∪ B) (b : ℕ) :
    S.partialDensity univ b ≤ A.partialDensity univ b + B.partialDensity univ b := by
  simp only [partialDensity,inter_univ,univ_inter,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hs : S ∩ Iio b ⊆ (A ∩ Iio b) ∪ (B ∩ Iio b) := by
    intro x hx
    rcases h hx.1 with ha | hb
    · exact Or.inl ⟨ha,hx.2⟩
    · exact Or.inr ⟨hb,hx.2⟩
  exact_mod_cast (ncard_le_ncard hs (((finite_Iio b).subset inter_subset_right).union
    ((finite_Iio b).subset inter_subset_right))).trans (ncard_union_le _ _)
end OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1_H1_R1
end
-- STEP Erdos470.erdos_470.variants.weird_pos_density.R1.H1.R1.H1
example : OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.variants.weird_pos_density.R1.H1.R1.H1
-- STEP Erdos470.erdos_470.variants.weird_pos_density.R1.H1.R1.H2
example : OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_weird_pos_density_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos470.erdos_470.variants.weird_pos_density.R1.H1.R1.H2
-- END Erdos470.erdos_470.variants.weird_pos_density.R1.H1.R1

-- ANC R Erdos473.erdos_473.variants.finite.R1
section

/-!
# Finite prime paths from two classes of even prime circles

Cut a circle at its closing edge for paths of even size. For odd sizes,
rotate a circle of the next even size and delete its largest entry.
Explicit prime paths cover sizes 2 through 16.
-/

namespace OMA.R_Erdos473_erdos_473_variants_finite_R1
/-- Removing the final vertex from a prime circle produces a prime path, provided the
circle has been rotated so that this vertex is last. -/
private theorem finite_of_cycle_with_last_fixed {n : ℕ}
    (a : Fin (n + 1) ≃ Fin (n + 1))
    (hlast : a (Fin.last n) = Fin.last n)
    (hcycle : ∀ k : Fin (n + 1),
      ((a k).val + 1 +
        (a ⟨(k.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩).val + 1).Prime) :
    ∃ b : Fin n ≃ Fin n, ∀ k : Fin n, ∀ hk : k.val + 1 < n,
      ((b k).val + 1 + (b ⟨k.val + 1, hk⟩).val + 1).Prime := by
  let f : Fin n → Fin n := fun i =>
    ⟨(a i.castSucc).val, by
      have hi := (a i.castSucc).isLt
      by_contra hnot
      have hval : (a i.castSucc).val = n := by omega
      have heq : a i.castSucc = Fin.last n := Fin.ext hval
      have hi' : i.castSucc = Fin.last n := a.injective (heq.trans hlast.symm)
      have : i.val = n := congrArg Fin.val hi'
      omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hv : (a i.castSucc).val = (a j.castSucc).val := by
      have hv := congrArg (fun x : Fin n => x.val) hij
      change (a i.castSucc).val = (a j.castSucc).val at hv
      exact hv
    have ha : a i.castSucc = a j.castSucc := Fin.ext hv
    have hij' : i.castSucc = j.castSucc := a.injective ha
    have hval : i.val = j.val := by
      have hvij := congrArg (fun z : Fin (n + 1) => z.val) hij'
      simpa using hvij
    exact Fin.ext hval
  let b : Fin n ≃ Fin n := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨b, ?_⟩
  intro k hk
  have hmod : (k.castSucc.val + 1) % (n + 1) = k.val + 1 := by
    rw [Fin.val_castSucc]
    exact Nat.mod_eq_of_lt (by omega)
  have hidx : (⟨(k.castSucc.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)) =
      (⟨k.val + 1, by omega⟩ : Fin (n + 1)) := by
    apply Fin.ext
    exact hmod
  have hp := hcycle k.castSucc
  rw [hidx] at hp
  have hnext : (⟨k.val + 1, hk⟩ : Fin n).castSucc =
      (⟨k.val + 1, by omega⟩ : Fin (n + 1)) := by
    apply Fin.ext
    rfl
  rw [← hnext] at hp
  have hb (i : Fin n) : (b i).val = (f i).val := rfl
  rw [hb k, hb ⟨k.val + 1, hk⟩]
  simpa [f, Fin.val_castSucc] using hp


private theorem finite_of_cycle {n : ℕ} (a : Fin (n + 1) ≃ Fin (n + 1))
    (ha : ∀ k : Fin (n + 1),
      ((a k).val + 1 +
        (a ⟨(k.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩).val + 1).Prime) :
    ∃ b : Fin n ≃ Fin n, ∀ k : Fin n, ∀ hk : k.val + 1 < n,
      ((b k).val + 1 + (b ⟨k.val + 1, hk⟩).val + 1).Prime := by
  let d := a.symm (Fin.last n) - Fin.last n
  let b : Fin (n + 1) ≃ Fin (n + 1) := (Equiv.addRight d).trans a
  have hnext (k : Fin (n + 1)) :
      (⟨(k.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)) = k + 1 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  simp_rw [hnext] at ha
  apply finite_of_cycle_with_last_fixed b
  · change a (Fin.last n + (a.symm (Fin.last n) - Fin.last n)) = Fin.last n
    have harg : Fin.last n + (a.symm (Fin.last n) - Fin.last n) =
        a.symm (Fin.last n) := by abel
    exact (congrArg a harg).trans (a.apply_symm_apply _)
  · intro k
    rw [hnext]
    change ((a (k + d)).val + 1 + (a ((k + 1) + d)).val + 1).Prime
    rw [add_right_comm k 1 d]
    exact ha (k + d)

private theorem checked_path {n : ℕ} (f : Fin n → Fin n) (hb : Function.Bijective f)
    (hp : ∀ k : Fin n, ∀ h : k.val + 1 < n,
      ((f k).val + 1 + ((f ⟨k.val + 1, h⟩).val + 1)).Prime) :
    ∃ a : Fin n ≃ Fin n, ∀ k : Fin n, ∀ h : k.val + 1 < n,
      ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime :=
  ⟨Equiv.ofBijective f hb, hp⟩

-- Certificates for the small cases of the finite prime-sum ordering, n = 2 through 16.
-- Search space per order: simple paths on 1..n, extending only by a prime sum.
-- Dense bipartite prime-sum graphs at these orders make backtracking practical.
-- Stop at the first witness per order or after 100000 search nodes per order.
theorem small_path (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 16) :
    ∃ a : Fin n ≃ Fin n, ∀ k : Fin n, ∀ h : k.val + 1 < n,
      ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime := by
  interval_cases n
  · exact checked_path ![0, 1] (by decide) (by decide)
  · exact checked_path ![0, 1, 2] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3] (by decide) (by decide)
  · exact checked_path ![0, 3, 2, 1, 4] (by decide) (by decide)
  · exact checked_path ![0, 3, 2, 1, 4, 5] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3, 6, 5, 4] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3, 6, 5, 4, 7] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3, 6, 5, 4, 7, 8] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3, 6, 5, 4, 7, 8, 9] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3, 6, 9, 8, 7, 4, 5, 10] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3, 6, 5, 4, 11, 10, 7, 8, 9] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3, 6, 5, 4, 11, 10, 7, 8, 9, 12] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3, 6, 5, 12, 9, 8, 7, 10, 11, 4, 13] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3, 6, 5, 4, 11, 10, 7, 14, 13, 8, 9, 12] (by decide) (by decide)
  · exact checked_path ![0, 1, 2, 3, 6, 5, 4, 11, 10, 7, 8, 9, 12, 15, 14, 13] (by decide) (by decide)


/-- Prime circles of order divisible by four, beyond the verified small cases. -/
def H1 : Prop :=
  ∀ n : ℕ, (hn : 18 ≤ n) → n % 4 = 0 → ∃ a : Fin n ≃ Fin n, ∀ k : Fin n,
    ((a k).val + 1 + (a ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val + 1).Prime

/-- Prime circles of order two modulo four, beyond the verified small cases. -/
def H2 : Prop :=
  ∀ n : ℕ, (hn : 18 ≤ n) → n % 4 = 2 → ∃ a : Fin n ≃ Fin n, ∀ k : Fin n,
    ((a k).val + 1 + (a ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val + 1).Prime
end OMA.R_Erdos473_erdos_473_variants_finite_R1
end

-- BEGIN Erdos473.erdos_473.variants.finite.R1.H1.R1
section

/-! The two-reflection construction of Hong-Bin Chen, Hung-Lin Fu and
Jun-Yi Guo, *Hamiltonicity in Prime Sum Graphs*, Graphs and Combinatorics
37 (2021), DOI 10.1007/s00373-020-02241-1.

Odd vertices are 2i+1 and even vertices are 2j+2, indexed modulo m.
A reflection matching i+j=r mod m has at most two possible edge sums.
Alternating reflections with indices u and v translates the odd index by
v−u, hence gives one circle when the difference is coprime to m. -/

namespace PrimeCircles

private theorem prime_sum_of_residue {m r i j : ℕ}
    (hr : r < m) (hi : i < m) (hj : j < m)
    (he : Nat.ModEq m (i+j) r) (low : (2*r+3).Prime)
    (high : r+1 < m → (2*r+3+2*m).Prime) : (2*(i+j)+3).Prime := by
  change (i+j)%m = r%m at he
  rw [Nat.mod_eq_of_lt hr] at he
  by_cases hs : i+j < m
  · rw [Nat.mod_eq_of_lt hs] at he
    simpa [he] using low
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ i+j), Nat.mod_eq_of_lt (by omega)] at he
    have h := high (by omega)
    convert h using 1
    omega

theorem reflection_circle (m u v : ℕ) (hm : 0 < m) (huv : u < v) (hv : v < m)
    (hcop : (v-u).Coprime m)
    (hulo : (2*u+3).Prime) (huhi : u+1 < m → (2*u+3+2*m).Prime)
    (hvlo : (2*v+3).Prime) (hvhi : v+1 < m → (2*v+3+2*m).Prime) :
    ∃ a : Fin (2*m) ≃ Fin (2*m), ∀ k : Fin (2*m),
      ((a k).val + 1 + (a ⟨(k.val+1)%(2*m), Nat.mod_lt _ (by omega)⟩).val + 1).Prime := by
  let d := v-u
  let i (k : Fin (2*m)) := d*(k.val/2)%m
  let j (k : Fin (2*m)) := if i k ≤ u then u-i k else u+m-i k
  have hi (k : Fin (2*m)) : i k < m := Nat.mod_lt _ hm
  have hj (k : Fin (2*m)) : j k < m := by
    have := hi k
    dsimp [j]
    split <;> omega
  have pair (k : Fin (2*m)) : Nat.ModEq m (i k+j k) u := by
    dsimp only [j]
    split
    · rw [show i k+(u-i k)=u by omega]
    · have := hi k
      rw [show i k+(u+m-i k)=u+m by omega]
      exact Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl |>.symm
  let f (k : Fin (2*m)) : Fin (2*m) :=
    ⟨if k.val%2=0 then 2*i k else 2*j k+1, by
      have := hi k
      have := hj k
      split <;> omega⟩
  have sameHalf (k l : Fin (2*m)) (h : i k=i l) : k.val/2=l.val/2 := by
    have e : Nat.ModEq m (d*(k.val/2)) (d*(l.val/2)) := h
    exact (Nat.ModEq.cancel_left_of_coprime hcop.symm e).eq_of_lt_of_lt
      (by have := k.isLt; omega) (by have := l.isLt; omega)
  have injective : Function.Injective f := by
    intro k l h
    have hv' := congrArg Fin.val h
    change (if k.val%2=0 then 2*i k else 2*j k+1) =
      (if l.val%2=0 then 2*i l else 2*j l+1) at hv'
    apply Fin.ext
    split at hv' <;> split at hv'
    · have := sameHalf k l (by omega)
      omega
    · omega
    · omega
    · have hje : j k = j l := by omega
      have hjk := pair k
      have hjl := pair l
      rw [hje] at hjk
      have eq := (Nat.ModEq.add_right_cancel' _ (hjk.trans hjl.symm)).eq_of_lt_of_lt (hi k) (hi l)
      have := sameHalf k l eq
      omega
  let e := Equiv.ofBijective f ⟨injective, Finite.surjective_of_injective injective⟩
  refine ⟨e, ?_⟩
  intro k
  let t : Fin (2*m) := ⟨(k.val+1)%(2*m), Nat.mod_lt _ (by omega)⟩
  have kt := k.isLt
  change ((if k.val%2=0 then 2*i k else 2*j k+1) + 1 +
    (if t.val%2=0 then 2*i t else 2*j t+1) + 1).Prime
  have next : t.val = if k.val+1 < 2*m then k.val+1 else 0 := by
    dsimp [t]
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [show k.val+1 = 2*m by omega, Nat.mod_self]
  by_cases even : k.val%2=0
  · have nt : t.val=k.val+1 := by rw [next,if_pos (by omega)]
    have ij : i t=i k := by
      have hk : t.val/2=k.val/2 := by omega
      simp only [i,hk]
    have jj : j t=j k := by simp only [j,ij]
    rw [if_pos even,if_neg (by omega),jj]
    convert prime_sum_of_residue (by omega : u < m) (hi k) (hj k) (pair k) hulo huhi using 1
    omega
  · have ev : t.val%2=0 := by rw [next]; split <;> omega
    have step : Nat.ModEq m (t.val/2) (k.val/2+1) := by
      rw [next]
      split
      · rw [show (k.val+1)/2=k.val/2+1 by omega]
      · rw [show k.val/2+1=m by omega]
        simp [Nat.ModEq]
    have moved : Nat.ModEq m (i t) (i k+d) := by
      calc
        i t ≡ d*(t.val/2) [MOD m] := Nat.mod_modEq _ _
        _ ≡ d*(k.val/2+1) [MOD m] := step.mul_left d
        _ = d*(k.val/2)+d := by ring
        _ ≡ i k+d [MOD m] := (Nat.mod_modEq _ _).symm.add_right d
    have hpair : Nat.ModEq m (i t+j k) v := by
      calc
        i t+j k ≡ i k+d+j k [MOD m] := moved.add_right _
        _ = i k+j k+d := by omega
        _ ≡ u+d [MOD m] := (pair k).add_right _
        _ = v := by dsimp [d]; omega
    rw [if_neg even,if_pos ev]
    convert prime_sum_of_residue hv (hi t) (hj k) hpair hvlo hvhi using 1
    omega

end PrimeCircles


namespace OMA.R_Erdos473_erdos_473_variants_finite_R1_H1_R1

/-- Finite arithmetic certificates for the two-reflection criterion. -/
def H1 : Prop :=
  ∀ m : ℕ, 10 ≤ m → m ≤ 5000 → m % 2 = 0 →
    ∃ u v, u < v ∧ v < m ∧ (v-u).Coprime m ∧
      (2*u+3).Prime ∧ ((u+1 < m) → (2*u+3+2*m).Prime) ∧
      (2*v+3).Prime ∧ ((v+1 < m) → (2*v+3+2*m).Prime)

/-- Larger orders for which the reflection criterion fails. -/
def H2 : Prop :=
  ∀ m : ℕ, (hm : 5000 < m) → m % 2 = 0 →
    (¬ ∃ u v, u < v ∧ v < m ∧ (v-u).Coprime m ∧
      (2*u+3).Prime ∧ ((u+1 < m) → (2*u+3+2*m).Prime) ∧
      (2*v+3).Prime ∧ ((v+1 < m) → (2*v+3+2*m).Prime)) →
    ∃ a : Fin (2*m) ≃ Fin (2*m), ∀ k : Fin (2*m),
      ((a k).val + 1 + (a ⟨(k.val+1)%(2*m), Nat.mod_lt _ (by omega)⟩).val + 1).Prime
end OMA.R_Erdos473_erdos_473_variants_finite_R1_H1_R1
end
-- STEP Erdos473.erdos_473.variants.finite.R1.H1.R1.H1
example : OMA.R_Erdos473_erdos_473_variants_finite_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos473_erdos_473_variants_finite_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos473.erdos_473.variants.finite.R1.H1.R1.H1
-- END Erdos473.erdos_473.variants.finite.R1.H1.R1

-- BEGIN Erdos479.erdos_479.R1
section

-- Reduction Erdos479.erdos_479.R1 of Erdős Problem 479
-- Credit: @jagong-cmu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: the known cases k = 0, k = -1, k = -2 and k = 2^i (i ≥ 1). Erdős and Graham credit k = 2^i and k = -1 to Graham, Lehmer and Lehmer; see also a note by Tang. k = -2 follows from the chain n -> 2^n + 2. H1 has a short elementary proof.
-- Note: the upstream binder ∀ᵉ (k : ℤ) (k ≠ 1) elaborates to ∀ (k k : ℤ), k ≠ 1 → ..., with an unused first k.
-- H2: every other k ≠ 1 (open; for k = 3 the least solution is n = 4700063497).

namespace OMA.R_Erdos479_erdos_479_R1

def H1 : Prop := ∀ k : ℤ, (k = 0 ∨ k = -1 ∨ k = -2 ∨ ∃ i : ℕ, 1 ≤ i ∧ k = 2 ^ i) →
    { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite

def H2 : Prop := ∀ k : ℤ, k ≠ 1 → ¬ (k = 0 ∨ k = -1 ∨ k = -2 ∨ ∃ i : ℕ, 1 ≤ i ∧ k = 2 ^ i) →
    { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite
end OMA.R_Erdos479_erdos_479_R1
end
-- STEP Erdos479.erdos_479.R1.H1
example : OMA.R_Erdos479_erdos_479_R1.H1 := by
  unfold OMA.R_Erdos479_erdos_479_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos479.erdos_479.R1.H1
-- END Erdos479.erdos_479.R1

-- BEGIN Erdos483.erdos_483.R1
section

-- Reduction Erdos483.erdos_483.R1 of Erdős Problem 483
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Exact-Threshold Exponential Schur Reduction of Erdős Problem 483

Reduces Erdős Problem 483 (`∃ C > (0 : ℝ), ∀ k > 0, ∃ N < C ^ k, Erdos483.Forces k N`) into two
exact, lossless components:
1. `H1`: **Integer-Base Lifting (`C + 1`) & `ℝ`-Elimination Bridge** — upgrades a pure-`ℕ` base
   `C ≥ 2` with `∀ k ≥ 1, Erdos483.Forces k (C ^ k)` into a real base `C + 1 > 0` satisfying
   `(C ^ k : ℝ) < (C + 1 : ℝ) ^ k` and `Forces k (C ^ k)` for all `k > 0`.
2. `H2`: **Pure-`ℕ` Exact-Power Schur-Forcing Core** — eliminates `ℝ`, real powers, and the
   existential threshold `∃ N : ℕ` completely: there exists `C : ℕ` with `2 ≤ C` such that for
   every `k ≥ 1`, `Erdos483.Forces k (C ^ k)`.
-/

namespace OMA.R_Erdos483_erdos_483_R1

/-- Integer-base lifting (`C + 1`) and `ℝ`-elimination bridge: `∃ C ≥ 2, ∀ k ≥ 1, Forces k (C ^ k)`
implies `Erdos483.erdos_483`. -/
def H1 : Prop :=
  (∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → Erdos483.Forces k (C ^ k)) →
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∃ N : ℕ, (N : ℝ) < C ^ k ∧ Erdos483.Forces k N

/-- Pure-`ℕ` exact-power Schur-forcing core: there exists `C : ℕ` with `2 ≤ C` such that for every
`k ≥ 1`, every `k`-coloring of `{1, ..., C ^ k}` contains a monochromatic Schur triple `a + b = c`. -/
def H2 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → Erdos483.Forces k (C ^ k)
end OMA.R_Erdos483_erdos_483_R1
end
-- STEP Erdos483.erdos_483.R1.H1
example : OMA.R_Erdos483_erdos_483_R1.H1 := by
  unfold OMA.R_Erdos483_erdos_483_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos483.erdos_483.R1.H1
-- END Erdos483.erdos_483.R1
