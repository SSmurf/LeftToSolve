import Mathlib
import FormalConjectures.ErdosProblems.«1099»
import FormalConjectures.ErdosProblems.«1101»
import FormalConjectures.ErdosProblems.«1106»
import FormalConjectures.ErdosProblems.«1107»
import FormalConjectures.ErdosProblems.«1109»
import FormalConjectures.ErdosProblems.«1113»
import FormalConjectures.ErdosProblems.«1122»
import FormalConjectures.ErdosProblems.«1129»
import FormalConjectures.ErdosProblems.«1130»
import Mathlib.Analysis.PSeries
set_option maxHeartbeats 40000

-- BEGIN Erdos1099.erdos_1099.variants.factorial.R1
section

/-!
# Bounded divisor-gap powers for factorials

Tenenbaum's admissibility result gives the factorial divisor approximation in H1.
H2 is the gap summation theorem for sequences ordered by divisibility, specialized
to the function u ↦ u ^ α. The remaining sum is bounded by a convergent p-series.
See "Sur un problème extrémal en arithmétique" (1987), Theorems 2 and 3 and the
factorial argument following Theorem 3, with the corrigendum (2000).
-/

-- Credit: @dk8827

open Finset
open scoped BigOperators

namespace OMA.R_Erdos1099_erdos_1099_variants_factorial_R1

def H1 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ M : ℝ, 0 < M ∧
    ∀ k : ℕ, 2 ≤ k → ∀ x : ℝ,
      Real.sqrt (((k - 1).factorial : ℕ) : ℝ) < x →
      x ≤ Real.sqrt ((k.factorial : ℕ) : ℝ) →
      ∃ d : ℕ, d ∣ k.factorial ∧ x < (d : ℝ) ∧
        (d : ℝ) ≤ (1 + M * (k : ℝ) ^ (-β)) * x

def H2 : Prop :=
  ∀ α : ℝ, 1 < α → ∀ (N : ℕ → ℕ) (ε : ℕ → ℝ),
    N 0 = 1 → N 1 = 1 → (∀ k, 0 < N k) → (∀ k, N k ∣ N (k + 1)) →
    (∀ k ≥ 2, 0 < ε k) →
    (∀ k ≥ 2, ∀ x : ℝ, Real.sqrt (N (k - 1) : ℝ) < x → x ≤ Real.sqrt (N k : ℝ) →
      ∃ d : ℕ, d ∣ N k ∧ x < (d : ℝ) ∧ (d : ℝ) ≤ (1 + ε k) * x) →
    ∀ n, Erdos1099.h α (N n) ≤
      ∑ k ∈ Icc 2 n, (1 + ε k) * (α * (ε k) ^ (α - 1)) *
        Real.log ((N k : ℝ) / (N (k - 1) : ℝ))
end OMA.R_Erdos1099_erdos_1099_variants_factorial_R1
end
-- STEP Erdos1099.erdos_1099.variants.factorial.R1.H1
example : OMA.R_Erdos1099_erdos_1099_variants_factorial_R1.H1 := by
  unfold OMA.R_Erdos1099_erdos_1099_variants_factorial_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1099.erdos_1099.variants.factorial.R1.H1
-- STEP Erdos1099.erdos_1099.variants.factorial.R1.H2
example : OMA.R_Erdos1099_erdos_1099_variants_factorial_R1.H2 := by
  unfold OMA.R_Erdos1099_erdos_1099_variants_factorial_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1099.erdos_1099.variants.factorial.R1.H2
-- END Erdos1099.erdos_1099.variants.factorial.R1

-- BEGIN Erdos1099.erdos_1099.variants.lcm.R1
section

-- Adapted from the factorial reduction by dk8827. H1 is the central divisor
-- estimate for least common multiples. H2 is Tenenbaum's general summation
-- theorem. The LCM increment divides k times the preceding LCM, giving the
-- logarithmic weight needed for the convergent majorant.

open Finset
open scoped BigOperators

namespace OMA.R_Erdos1099_erdos_1099_variants_lcm_R1

def H1 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ M : ℝ, 0 < M ∧
    ∀ k : ℕ, 2 ≤ k → ∀ x : ℝ,
      Real.sqrt (((Icc 1 (k - 1)).lcm id : ℕ) : ℝ) < x →
      x ≤ Real.sqrt (((Icc 1 k).lcm id : ℕ) : ℝ) →
      ∃ d : ℕ, d ∣ (Icc 1 k).lcm id ∧ x < (d : ℝ) ∧
        (d : ℝ) ≤ (1 + M * (k : ℝ) ^ (-β)) * x

def H2 : Prop :=
  ∀ α : ℝ, 1 < α → ∀ (N : ℕ → ℕ) (ε : ℕ → ℝ),
    N 0 = 1 → N 1 = 1 → (∀ k, 0 < N k) → (∀ k, N k ∣ N (k + 1)) →
    (∀ k ≥ 2, 0 < ε k) →
    (∀ k ≥ 2, ∀ x : ℝ, Real.sqrt (N (k - 1) : ℝ) < x → x ≤ Real.sqrt (N k : ℝ) →
      ∃ d : ℕ, d ∣ N k ∧ x < (d : ℝ) ∧ (d : ℝ) ≤ (1 + ε k) * x) →
    ∀ n, Erdos1099.h α (N n) ≤
      ∑ k ∈ Icc 2 n, (1 + ε k) * (α * (ε k) ^ (α - 1)) *
        Real.log ((N k : ℝ) / (N (k - 1) : ℝ))
end OMA.R_Erdos1099_erdos_1099_variants_lcm_R1
end
-- STEP Erdos1099.erdos_1099.variants.lcm.R1.H1
example : OMA.R_Erdos1099_erdos_1099_variants_lcm_R1.H1 := by
  unfold OMA.R_Erdos1099_erdos_1099_variants_lcm_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1099.erdos_1099.variants.lcm.R1.H1
-- STEP Erdos1099.erdos_1099.variants.lcm.R1.H2
example : OMA.R_Erdos1099_erdos_1099_variants_lcm_R1.H2 := by
  unfold OMA.R_Erdos1099_erdos_1099_variants_lcm_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1099.erdos_1099.variants.lcm.R1.H2
-- END Erdos1099.erdos_1099.variants.lcm.R1

-- BEGIN Erdos1101.erdos_1101.parts.i.R1
section

-- Reduction Erdos1101.erdos_1101.parts.i.R1 of Erdős Problem 1101 (Part i)
-- Credit: @Oceanswave

/-!
# Harmonic-Divergence (`k ≥ 2`) & Constant-Free Polynomial Reduction of Erdős Problem 1101 (Part i)

Reduces Erdős Problem 1101(i) (`¬ ∃ u, IsGood u ∧ ∃ k, u n =O[atTop] n^k`) into two exact,
lossless components:
1. `H1`: **Harmonic-Series Divergence (`k ≥ 2`) & Big-O Constant-Absorption Bridge** — proves from
   `Summable (fun n => 1 / (u n : ℝ))` and `Real.not_summable_natCast_inv` that no good sequence
   can satisfy `u n = O(n)` (`k ≤ 1`), and absorbs the Big-O constant into the degree (`k ↦ max 2 (k + 1)`)
   to turn `(u n : ℝ) =O[atTop] (n ^ k)` into a pure-`ℕ` constant-free bound `∀ᶠ n, u n ≤ n ^ m`
   with `2 ≤ m`.
2. `H2`: **Constant-Free Super-Linear Polynomial-Growth Core** — eliminates `=O[atTop]`, `ℝ`, and
   linear/constant exponents `k ≤ 1`: for every `IsGood u` and every `m ≥ 2`, `¬ ∀ᶠ n, u n ≤ n ^ m`.
-/

namespace OMA.R_Erdos1101_erdos_1101_parts_i_R1

open Nat Filter
open scoped Classical

/-- Harmonic-series divergence (`k ≥ 2`) and Big-O constant-absorption bridge: ruling out
constant-free polynomial bounds `u n ≤ n ^ m` (`m ≥ 2`) for good sequences implies
`Erdos1101.erdos_1101.parts.i`. -/
def H1 : Prop :=
  (∀ u : ℕ → ℕ, Erdos1101.IsGood u → ∀ m : ℕ, 2 ≤ m → ¬ ∀ᶠ n : ℕ in atTop, u n ≤ n ^ m) →
  ¬ ∃ u, Erdos1101.IsGood u ∧ ∃ k : ℕ, (fun n => (u n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ k)

/-- Constant-free super-linear polynomial-growth core: no good sequence `u` satisfies
`∀ᶠ n in atTop, u n ≤ n ^ m` for any `m ≥ 2`. -/
def H2 : Prop :=
  ∀ u : ℕ → ℕ, Erdos1101.IsGood u → ∀ m : ℕ, 2 ≤ m → ¬ ∀ᶠ n : ℕ in atTop, u n ≤ n ^ m
end OMA.R_Erdos1101_erdos_1101_parts_i_R1
end
-- STEP Erdos1101.erdos_1101.parts.i.R1.H1
example : OMA.R_Erdos1101_erdos_1101_parts_i_R1.H1 := by
  unfold OMA.R_Erdos1101_erdos_1101_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1101.erdos_1101.parts.i.R1.H1
-- END Erdos1101.erdos_1101.parts.i.R1

-- BEGIN Erdos1106.erdos_1106.parts.ii.R1
section

-- Reduction Erdos1106.erdos_1106.parts.ii.R1 of Erdős Problem 1106 (Part ii)
-- Credit: @Oceanswave

/-!
# Product-Elimination & Prime-Witness-Set Reduction of Erdős Problem 1106 (Part ii)

Reduces Erdős Problem 1106(ii) (`∀ᶠ n, #(∏ i ∈ Icc 1 n, partitionNumber i).primeFactors > n`) into
two exact, lossless components:
1. `H1`: **Partition Positivity (`0 < partitionNumber i`) & Prime-Witness Bridge** — proves
   `0 < Nat.partitionNumber i` for every `i` (constructing the all-ones partition
   `Multiset.replicate i 1`), deduces `∏ i ∈ Icc 1 n, partitionNumber i ≠ 0`, and lifts any
   `Finset` `S` of `> n` primes each dividing some `partitionNumber i` (`1 ≤ i ≤ n`) into
   `S ⊆ (∏ i ∈ Icc 1 n, partitionNumber i).primeFactors`.
2. `H2`: **Explicit Prime-Witness-Set Core** — eliminates the product `∏ i ∈ Icc 1 n`,
   `.primeFactors`, and `Filter.atTop`: there exists `N` such that every `n ≥ N` admits a finite
   set `S` of `> n` primes each dividing `Nat.partitionNumber i` for some `1 ≤ i ≤ n`.
-/

namespace OMA.R_Erdos1106_erdos_1106_parts_ii_R1

open Nat Finset Filter Topology
open scoped Classical

/-- Partition positivity and prime-witness bridge: existence of `> n` primes each dividing some
`Nat.partitionNumber i` (`1 ≤ i ≤ n`) implies `Erdos1106.erdos_1106.parts.ii`. -/
def H1 : Prop :=
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset ℕ, n < S.card ∧
      ∀ p ∈ S, p.Prime ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ p ∣ Nat.partitionNumber i) →
  ∀ᶠ n in atTop, #(∏ i ∈ Icc 1 n, partitionNumber i).primeFactors > n

/-- Explicit prime-witness-set core: there exists `N` such that for all `n ≥ N`, there is a
finite set `S` of more than `n` primes each dividing `Nat.partitionNumber i` for some
`1 ≤ i ≤ n`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset ℕ, n < S.card ∧
      ∀ p ∈ S, p.Prime ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ p ∣ Nat.partitionNumber i
end OMA.R_Erdos1106_erdos_1106_parts_ii_R1
end
-- STEP Erdos1106.erdos_1106.parts.ii.R1.H1
example : OMA.R_Erdos1106_erdos_1106_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos1106_erdos_1106_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1106.erdos_1106.parts.ii.R1.H1
-- END Erdos1106.erdos_1106.parts.ii.R1

-- BEGIN Erdos1107.erdos_1107.variants.two.R1
section

-- Credit: @marcusbuffett
-- Blomer, Uniform bounds for Fourier coefficients of theta-series with arithmetic applications,
-- Sections 3 and 5. Use a small prime coefficient coprime to the represented integer.
namespace OMA.R_Erdos1107_erdos_1107_variants_two_R1

open Finset Filter Real

private lemma two_test {q : ℕ} (hq : q % 8 = 7) (n : ℕ) : ∃ x y z : ZMod 8, (q : ZMod 8)^3 * x^2 + y^2 + z^2 = n ∧
    (x.val % 2 = 1 ∨ y.val % 2 = 1 ∨ z.val % 2 = 1) := by
  have h : ∀ a : ZMod 8, ∃ x y z : ZMod 8,
      7^3 * x^2 + y^2 + z^2 = a ∧ (x.val % 2 = 1 ∨ y.val % 2 = 1 ∨ z.val % 2 = 1) := by
    decide +kernel
  have hq' : (q : ZMod 8) = 7 := by
    calc (q : ZMod 8) = ((q % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q 8).symm
         _ = 7 := by rw [hq]; rfl
  rw [hq']
  exact h n

private lemma odd_test {q n : ℕ} (hq : q.Prime) (hnq : ¬ q ∣ n)
    (p : ℕ) (hp : p.Prime) : ∃ x y z : ZMod p, (q : ZMod p)^3 * x^2 + y^2 + z^2 = n ∧
    ((q : ZMod p) * x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hn : (n : ZMod p) = 0
  · have hpq : p ≠ q := by
      intro h
      exact hnq (h ▸ (ZMod.natCast_eq_zero_iff n p).mp hn)
    have hu : (q : ZMod p) ≠ 0 := by
      simpa only [ne_eq, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq] using hpq
    obtain ⟨y, z, h⟩ := ZMod.sq_add_sq p (- (q : ZMod p)^3)
    refine ⟨1, y, z, ?_, Or.inl (by simpa using hu)⟩
    rw [hn]; simp only [one_pow, mul_one]; linear_combination h
  · obtain ⟨y, z, h⟩ := ZMod.sq_add_sq p (n : ZMod p)
    refine ⟨0, y, z, by simpa using h, Or.inr ?_⟩
    by_contra! hh
    simp [hh.1, hh.2] at h
    exact hn h.symm

private lemma small_prime {n : ℕ} (hn : 1 < n)
    (ht : (16 * log n) / 8 ≤ ∑ p ∈ ((Icc 1 ⌊16 * log n⌋₊).filter fun p => p.Prime ∧ p % 8 = 7), log p) :
    ∃ q : ℕ, q.Prime ∧ q % 8 = 7 ∧ (q : ℝ) ≤ 16 * log n ∧ ¬ q ∣ n := by
  let S : Finset ℕ := ((Icc 1 ⌊16 * log n⌋₊).filter fun p => p.Prime ∧ p % 8 = 7)
  by_contra! h
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hi, hprime, hseven⟩ := mem_filter.mp hp
    have hle : (p : ℝ) ≤ 16 * log n := (Nat.floor_le (by positivity)).trans' (by
      exact_mod_cast (mem_Icc.mp hi).2)
    exact Nat.mem_primeFactors.mpr ⟨hprime, h p hprime hseven hle, by omega⟩
  have hprod : (∏ p ∈ S, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans n.prod_primeFactors_dvd
  have hpos (p : ℕ) (hp : p ∈ S) : (0 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hsub hp)).pos
  have hprodpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) := Finset.prod_pos hpos
  have hle : (∏ p ∈ S, (p : ℝ)) ≤ n := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) hprod
  have hlog := Real.log_le_log hprodpos hle
  rw [Real.log_prod (fun p hp => (hpos p hp).ne')] at hlog
  have hnlog : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  change (16 * log n) / 8 ≤ ∑ p ∈ S, log p at ht
  linarith

private lemma square_full (x : ℕ) : Nat.Full 2 (x^2) := by
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow h.2.1) 2

private lemma cube_square_full (q x : ℕ) : Nat.Full 2 (q^3 * x^2) := by
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  rcases h.1.dvd_mul.mp h.2.1 with hd | hd
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow hd) 2).trans
      (pow_dvd_pow q (by decide : 2 ≤ 3))) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow hd) 2) _

-- A weak Chebyshev lower bound in the progression 7 modulo 8.
def H1 : Prop :=
  ∀ᶠ x : ℝ in atTop, x / 8 ≤ ∑ p ∈ ((Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ p % 8 = 7), log p

-- Uniform ternary local-to-global estimate for the forms of logarithmic level
-- growth. This isolates the theta-series estimate from the prime selection.
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → q % 2 = 1 →
    (q : ℝ) ≤ 16 * log n → ¬ q ∣ n → (∃ x y z : ZMod 8, (q : ZMod 8)^3 * x^2 + y^2 + z^2 = n ∧
    (x.val % 2 = 1 ∨ y.val % 2 = 1 ∨ z.val % 2 = 1)) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → (∃ x y z : ZMod p, (q : ZMod p)^3 * x^2 + y^2 + z^2 = n ∧
    ((q : ZMod p) * x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0))) →
    ∃ x y z : ℕ, q^3*x^2 + y^2 + z^2 = n
end OMA.R_Erdos1107_erdos_1107_variants_two_R1
end
-- STEP Erdos1107.erdos_1107.variants.two.R1.H1
example : OMA.R_Erdos1107_erdos_1107_variants_two_R1.H1 := by
  unfold OMA.R_Erdos1107_erdos_1107_variants_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1107.erdos_1107.variants.two.R1.H1
-- END Erdos1107.erdos_1107.variants.two.R1

-- BEGIN Erdos1107.erdos_1107.variants.two.R2
section

-- Reduction Erdos1107.erdos_1107.variants.two.R2 of Erdős Problem 1107 — two
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is Legendre's three-square theorem. H2 is Heath-Brown's theorem restricted to n = 7 mod 8.
-- Every other large n is handled here: non-exceptional n are three squares, and
-- n = 4^a (8b+7) with a >= 1 is (2x)^2 + (2y)^2 + 2^3 z^2 via Legendre applied to n/2.

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R2

open Filter

-- Legendre's three-square theorem (sufficiency direction).
def H1 : Prop :=
  ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n

-- Heath-Brown: every large n = 7 mod 8 is a sum of three squarefull numbers.
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 8 = 7 → ∃ a b c : ℕ, (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧
    (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧ (∀ p ∈ c.primeFactors, p ^ 2 ∣ c) ∧ a + b + c = n

lemma full_sq (x : ℕ) : Nat.Full 2 (x ^ 2) := by
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow h.2.1) 2

lemma full_mul {a b : ℕ} (ha : Nat.Full 2 a) (hb : Nat.Full 2 b) : Nat.Full 2 (a * b) := by
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  rcases a.eq_zero_or_pos with rfl | ha0
  · simp
  rcases b.eq_zero_or_pos with rfl | hb0
  · simp
  rcases h.1.dvd_mul.mp h.2.1 with hd | hd
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨h.1, hd, ha0.ne'⟩)) _
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨h.1, hd, hb0.ne'⟩)) _

lemma full_cube_mul_sq (q x : ℕ) : Nat.Full 2 (q ^ 3 * x ^ 2) := by
  have hq : Nat.Full 2 (q ^ 3) := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact (pow_dvd_pow_of_dvd (h.1.dvd_of_dvd_pow h.2.1) 2).trans (pow_dvd_pow q (by norm_num))
  exact full_mul hq (full_sq x)

lemma of_three {a b c n : ℕ} (ha : Nat.Full 2 a) (hb : Nat.Full 2 b) (hc : Nat.Full 2 c)
    (h : a + b + c = n) : Erdos1107.SumOfRPowerful 2 n := by
  refine ⟨[a, b, c], by simp, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · simp [← h, add_assoc]

-- 2 * 4^k * m (m odd) is never of the form 4^c (8d+7): odd versus even 2-adic valuation.
lemma not_exc (k m : ℕ) (hm : m % 2 = 1) : ∀ c d : ℕ, 2 * 4 ^ k * m ≠ 4 ^ c * (8 * d + 7) := by
  induction k with
  | zero =>
    intro c d h
    rcases c with _ | c
    · simp only [pow_zero, mul_one, one_mul] at h; omega
    · have h' : 2 * m = 4 * (4 ^ c * (8 * d + 7)) := by rw [pow_succ] at h; linarith
      omega
  | succ k ih =>
    intro c d h
    rcases c with _ | c
    · have h' : 2 * (4 * (4 ^ k * m)) = 8 * d + 7 := by rw [pow_succ] at h; linarith
      omega
    · apply ih c d
      have h' : 4 * (2 * 4 ^ k * m) = 4 * (4 ^ c * (8 * d + 7)) := by
        rw [pow_succ, pow_succ] at h; linarith
      omega
end OMA.R_Erdos1107_erdos_1107_variants_two_R2
end
-- STEP Erdos1107.erdos_1107.variants.two.R2.H1
example : OMA.R_Erdos1107_erdos_1107_variants_two_R2.H1 := by
  unfold OMA.R_Erdos1107_erdos_1107_variants_two_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1107.erdos_1107.variants.two.R2.H1
-- END Erdos1107.erdos_1107.variants.two.R2

-- BEGIN Erdos1109.erdos_1109.R1
section
/-! Erdős 1109 split at exponent three quarters.

The classical Erdős–Sárközy bound (1987) `f N ≪ N ^ (3 / 4) * log N` settles every exponent
`ε > 3 / 4` (H1). The open part of the problem is the range `0 < ε ≤ 3 / 4` (H2).
This is a classical case, not progress on the conjecture. -/
namespace OMA.R_Erdos1109_erdos_1109_R1
open Filter Asymptotics Erdos1109

/-- Erdős–Sárközy range: `f N ≪ N ^ ε` for every `ε > 3 / 4`. -/
def H1 : Prop := ∀ ε : ℝ, 3 / 4 < ε →
  (fun N : ℕ => (f N : ℝ)) ≪ fun N : ℕ => (N : ℝ) ^ ε

/-- The open range `0 < ε ≤ 3 / 4`. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 3 / 4 →
  (fun N : ℕ => (f N : ℝ)) ≪ fun N : ℕ => (N : ℝ) ^ ε
end OMA.R_Erdos1109_erdos_1109_R1
end
-- STEP Erdos1109.erdos_1109.R1.H1
example : OMA.R_Erdos1109_erdos_1109_R1.H1 := by
  unfold OMA.R_Erdos1109_erdos_1109_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1109.erdos_1109.R1.H1
-- END Erdos1109.erdos_1109.R1

-- BEGIN Erdos1113.erdos_1113.R1
section

/-! A reduction to the explicit Filaseta-Finch-Kozek fourth-power candidate
and its exceptional exponent class. Credit: @LDJAI. -/
namespace OMA.R_Erdos1113_erdos_1113_R1

/-- The known fourth-power example of Filaseta, Finch and Kozek. -/
def H1 : Prop := Nat.IsSierpinskiNumber (44745755 ^ 4)

/-- Escape every bounded prime pool within the algebraically factored class. -/
def H2 : Prop := ∀ B : ℕ, ∃ u : ℕ, ∀ p : ℕ, p.Prime → p ≤ B →
  ¬ p ∣ 44745755 ^ 4 * 2 ^ (4*u+2) + 1
end OMA.R_Erdos1113_erdos_1113_R1
end
-- STEP Erdos1113.erdos_1113.R1.H1
example : OMA.R_Erdos1113_erdos_1113_R1.H1 := by
  unfold OMA.R_Erdos1113_erdos_1113_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1113.erdos_1113.R1.H1
-- END Erdos1113.erdos_1113.R1

-- BEGIN Erdos1113.erdos_1113.variants.filaseta_finch_kozek.R1
section
/-! The Filaseta–Finch–Kozek conjecture minus two classical covering families.

Every `k ≡ 78557 (mod 3·5·7·13·19·37·73)` has the covering set `{3, 5, 7, 13, 19, 37, 73}`
(Selfridge 1962), and every `k ≡ 271129 (mod 3·5·7·13·17·241)` has the covering set
`{3, 5, 7, 13, 17, 241}`: in each case two has period dividing 36 (resp. 24) modulo every prime
of the set, and the residues of the exponent are covered (H1). The open part is the conjecture for
Sierpiński numbers outside these two residue classes (H2).
This is a classical case, not progress on the conjecture. -/
namespace OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1
open Erdos1113

/-- The two classical covering families of Selfridge (78557) and of 271129. -/
def H1 : Prop := ∀ k : ℕ,
    (k ≡ 78557 [MOD 70050435] ∨ k ≡ 271129 [MOD 5592405]) → HasFinitePrimeCoveringSet k

/-- The open core: the conjecture for Sierpiński numbers outside the two families. -/
def H2 : Prop := ∀ k : ℕ, k.IsSierpinskiNumber →
    ¬ k ≡ 78557 [MOD 70050435] → ¬ k ≡ 271129 [MOD 5592405] →
    k.IsPerfectPower ∨ HasFinitePrimeCoveringSet k
end OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1
end
-- STEP Erdos1113.erdos_1113.variants.filaseta_finch_kozek.R1.H1
example : OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1.H1 := by
  unfold OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1113.erdos_1113.variants.filaseta_finch_kozek.R1.H1
-- END Erdos1113.erdos_1113.variants.filaseta_finch_kozek.R1

-- BEGIN Erdos1122.erdos_1122.R1
section
/-! Erdős 1122 split into Erdős's 1946 theorem and a monotonicity statement.

Erdős (1946) proved that a nondecreasing additive function is a multiple of the logarithm (H1).
So the problem is equivalent to showing that an additive function whose set of descents
`{n | f (n + 1) < f n}` has density zero has no descents at all (H2). H2 is necessary: if
`f = c * log` with density-zero descents then `c ≥ 0`, and then `f` is nondecreasing.
This is a classical case, not progress on the conjecture. -/
namespace OMA.R_Erdos1122_erdos_1122_R1
open Filter

/-- Erdős (1946): a nondecreasing additive function is `c * log n`. -/
def H1 : Prop := ∀ f : ℕ → ℝ,
    (∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b) →
    (∀ n ≥ 1, f n ≤ f (n + 1)) →
    ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n

/-- The open core: density-zero descents force no descents. -/
def H2 : Prop := ∀ f : ℕ → ℝ,
    (∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    ∀ n ≥ 1, f n ≤ f (n + 1)
end OMA.R_Erdos1122_erdos_1122_R1
end
-- STEP Erdos1122.erdos_1122.R1.H1
example : OMA.R_Erdos1122_erdos_1122_R1.H1 := by
  unfold OMA.R_Erdos1122_erdos_1122_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1122.erdos_1122.R1.H1
-- END Erdos1122.erdos_1122.R1

-- BEGIN Erdos1129.erdos_1129.variants.erdos_lower_bound.R1
section

-- Reduction Erdos1129.erdos_1129.variants.erdos_lower_bound.R1 of Erdős Problem 1129 — erdos lower bound
-- Credit: @koolkao
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Route (Brutman 1978, via de Boor and Pinkus 1978): every node set has Lebesgue constant at least
-- the smallest interior local maximum of any canonical node set (H1, the conjecture of Erdős proved
-- by de Boor and Pinkus). For the expanded Chebyshev nodes every interior local maximum is at least
-- (2/pi) log n - C (H2, an explicit computation at the extrema cos(j pi / n) of T_n). The case n = 1
-- is the trivial bound 1 <= Lambda.

namespace OMA.R_Erdos1129_erdos_1129_variants_erdos_lower_bound_R1

open Erdos1129 Finset Real

-- H1 (conjecture of Erdős, proved by de Boor and Pinkus, J. Approx. Theory 24 (1978) 289-303, and
-- Kilgore, ibid. 273-288; see Brutman, Ann. Numer. Math. 4 (1997), and Ibrahimoglu, J. Inequal.
-- Appl. 2016:93, Section 3.7). For a canonical node set y (x_1 = -1, x_n = 1) the smallest of the
-- local maxima lambda_1(y), ..., lambda_(n-1)(y) between consecutive nodes is at most the optimal
-- Lebesgue constant, hence at most the Lebesgue constant of every node set x in [-1, 1].
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ y x : Fin n → ℝ, IsCanonical y → IsNodeSet x →
    ∃ j ∈ Finset.Icc 1 (n - 1), gapMax y j ≤ lebesgueConstant x

-- H2 (expanded Chebyshev nodes; Brutman, SIAM J. Numer. Anal. 15 (1978) 694-704, and Rivlin, The
-- Chebyshev Polynomials, Section 1.3). The nodes -cos((2k+1) pi/(2n)) / cos(pi/(2n)), k < n, form a
-- canonical node set, and each of its interior local maxima exceeds (2/pi) log n - C. By affine
-- invariance the j-th one equals the maximum of the Lebesgue function of the zeros of T_n between
-- two consecutive zeros, and at the extremum cos(j pi/n) of T_n that function equals
-- (1/n) sum_k sin t_k / |cos(j pi/n) - cos t_k|, which is (2/pi) log n + O(1).
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    IsCanonical (fun k : Fin n => -Real.cos ((2 * k + 1) * π / (2 * n)) / Real.cos (π / (2 * n))) ∧
    ∀ j ∈ Finset.Icc 1 (n - 1), 2 / π * Real.log n - C <
      gapMax (fun k : Fin n => -Real.cos ((2 * k + 1) * π / (2 * n)) / Real.cos (π / (2 * n))) j

lemma bdd_L {n : ℕ} (x : Fin n → ℝ) : BddAbove (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1) := by
  refine (isCompact_Icc.image ?_).bddAbove
  unfold lebesgueFunction
  exact continuous_finsetSum _ fun k _ => (Polynomial.continuous _).abs

lemma one_le_Lam {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : IsNodeSet x) :
    1 ≤ lebesgueConstant x := by
  set j : Fin n := ⟨0, by omega⟩
  have e : ∀ k, (Lagrange.basis univ x k).eval (x j) = if k = j then 1 else 0 := by
    intro k
    split_ifs with h
    · subst h; exact Lagrange.eval_basis_self hx.1.injective.injOn (mem_univ _)
    · exact Lagrange.eval_basis_of_ne h (mem_univ _)
  have hL : lebesgueFunction x (x j) = 1 := by
    simp only [lebesgueFunction, e]
    rw [sum_eq_single j (fun b _ hb => by rw [if_neg hb]; norm_num) (by simp)]
    simp
  have := le_csSup (bdd_L x) (Set.mem_image_of_mem _ (hx.2 j))
  rw [hL] at this
  exact this
end OMA.R_Erdos1129_erdos_1129_variants_erdos_lower_bound_R1
end
-- STEP Erdos1129.erdos_1129.variants.erdos_lower_bound.R1.H1
example : OMA.R_Erdos1129_erdos_1129_variants_erdos_lower_bound_R1.H1 := by
  unfold OMA.R_Erdos1129_erdos_1129_variants_erdos_lower_bound_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1129.erdos_1129.variants.erdos_lower_bound.R1.H1
-- STEP Erdos1129.erdos_1129.variants.erdos_lower_bound.R1.H2
example : OMA.R_Erdos1129_erdos_1129_variants_erdos_lower_bound_R1.H2 := by
  unfold OMA.R_Erdos1129_erdos_1129_variants_erdos_lower_bound_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1129.erdos_1129.variants.erdos_lower_bound.R1.H2
-- END Erdos1129.erdos_1129.variants.erdos_lower_bound.R1

-- BEGIN Erdos1130.erdos_1130.parts.i.R1
section

-- Reduction Erdos1130.erdos_1130.parts.i.R1 of Erdős Problem 1130 — i
-- Credit: @ashnewmanjones
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The split follows the literature proof: Erdős inequality (Kilgore, de Boor and Pinkus)
-- plus a node set whose Lebesgue constant is O(log n) (the Chebyshev nodes, Erdős 1961).

namespace OMA.R_Erdos1130_erdos_1130_parts_i_R1

open Erdos1129 Erdos1130

-- The Erdős inequality (Kilgore 1977/78, de Boor and Pinkus 1978): for any two node sets
-- x and y with n ≥ 2 nodes, the smallest local maximum Υ(x) of the Lebesgue function of x
-- is at most the Lebesgue constant of y. Equivalently Υ(x) ≤ Λ*, the minimal Lebesgue constant.
def H1 : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ), 2 ≤ n → IsNodeSet x → IsNodeSet y →
    upsilon x ≤ lebesgueConstant y

-- Some node set has Lebesgue constant O(log n): for instance the Chebyshev nodes, whose
-- Lebesgue constant is below (2/π) log n + O(1) (Erdős 1961, p. 236).
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∃ y : Fin n → ℝ, IsNodeSet y ∧ lebesgueConstant y ≤ C * Real.log n
end OMA.R_Erdos1130_erdos_1130_parts_i_R1
end
-- STEP Erdos1130.erdos_1130.parts.i.R1.H1
example : OMA.R_Erdos1130_erdos_1130_parts_i_R1.H1 := by
  unfold OMA.R_Erdos1130_erdos_1130_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1130.erdos_1130.parts.i.R1.H1
-- STEP Erdos1130.erdos_1130.parts.i.R1.H2
example : OMA.R_Erdos1130_erdos_1130_parts_i_R1.H2 := by
  unfold OMA.R_Erdos1130_erdos_1130_parts_i_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1130.erdos_1130.parts.i.R1.H2
-- END Erdos1130.erdos_1130.parts.i.R1
