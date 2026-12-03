import Mathlib
import FormalConjectures.ErdosProblems.«323»
import FormalConjectures.ErdosProblems.«338»
import FormalConjectures.ErdosProblems.«342»
import FormalConjectures.ErdosProblems.«344»
import FormalConjectures.ErdosProblems.«352»
import FormalConjectures.ErdosProblems.«357»
import FormalConjectures.ErdosProblems.«358»
set_option maxHeartbeats 40000

-- BEGIN Erdos323.erdos_323.parts.ii.R1
section

/-!
# Erdős 323 (ii): split by the number of summands
Credit: @jarrettbranch

`f k m x` counts the integers `≤ x` that are sums of `m` nonnegative `k`th powers; the target
asks for `f k m x ≫ x ^ (m / k)` whenever `1 ≤ m < k`.

* `m = 1` is proved here in full: the `k`th powers `0 ^ k, 1 ^ k, …, a ^ k` with
  `a = ⌊x ^ (1 / k)⌋` are distinct and `≤ x`, so `f k 1 x ≥ a + 1 > x ^ (1 / k)`.
* `H1`: the binary case `m = 2`, `k ≥ 3`: integers `≤ x` that are sums of two `k`th powers.
  This is the case of numbers represented by the binary form `X ^ k + Y ^ k`, where results
  of Erdős–Mahler type are available (at least when that form is irreducible).
* `H2`: `3 ≤ m < k`, the open core.
-/

namespace OMA.R_Erdos323_erdos_323_parts_ii_R1

open Filter Asymptotics

/-- Sums of two `k`th powers, `k ≥ 3`: `f k 2 x ≫ x ^ (2 / k)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 < k →
    (fun (x : ℕ) ↦ (x : ℝ) ^ ((2 : ℝ) / (k : ℝ))) =O[atTop]
      (fun (x : ℕ) ↦ (Erdos323.f k 2 x : ℝ))

/-- Sums of `m` `k`th powers with `3 ≤ m < k`: `f k m x ≫ x ^ (m / k)`. -/
def H2 : Prop :=
  ∀ k m : ℕ, 3 ≤ m → m < k →
    (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop]
      (fun (x : ℕ) ↦ (Erdos323.f k m x : ℝ))
end OMA.R_Erdos323_erdos_323_parts_ii_R1
end
-- STEP Erdos323.erdos_323.parts.ii.R1.H1
example : OMA.R_Erdos323_erdos_323_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos323_erdos_323_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos323.erdos_323.parts.ii.R1.H1
-- END Erdos323.erdos_323.parts.ii.R1

-- BEGIN Erdos323.erdos_323.variants.k_eq_2.R1
section

/-!
The leading term for a multiplicative set satisfying Condition B is taken from
Pieter Moree, *Counting numbers in multiplicative sets: Landau versus Ramanujan*,
Theorem 2, https://archive.mpim-bonn.mpg.de/id/eprint/3346/.
The other analytic input is the prime number theorem for the class 1 modulo 4,
with the prime 2 included in the count. The reduction proves the arithmetic and
counting comparisons needed to apply these results.
-/

open Filter Asymptotics
open scoped Asymptotics

namespace OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1

/-- The leading-term consequence of Moree's Theorem 2 at prime density one half. -/
def H1 : Prop :=
  ∀ A : Set ℕ, 1 ∈ A →
    (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → (m * n ∈ A ↔ m ∈ A ∧ n ∈ A)) →
    (fun x : ℕ => ({p : ℕ | p ≤ x ∧ p.Prime ∧ p ∈ A}.ncard : ℝ) -
      (1 / 2 : ℝ) * (∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t))
      =O[atTop] (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ 3) →
    ∃ c : ℝ, 0 < c ∧
      (fun x : ℕ => ({n : ℕ | 0 < n ∧ n ≤ x ∧ n ∈ A}.ncard : ℝ)) ~[atTop]
        (fun x : ℕ => c * (x : ℝ) / Real.sqrt (Real.log (x : ℝ)))

/-- The prime number theorem for primes that can be sums of two squares. -/
def H2 : Prop :=
  (fun x : ℕ => ({p : ℕ | p ≤ x ∧ p.Prime ∧ p % 4 ≠ 3}.ncard : ℝ) -
    (1 / 2 : ℝ) * (∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t))
    =O[atTop] (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ 3)

lemma representable_iff (n : ℕ) :
    (∃ v : Fin 2 → ℕ, n = ∑ i, v i ^ 2) ↔
      ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.factorization p) := by
  have hpair : (∃ v : Fin 2 → ℕ, n = ∑ i, v i ^ 2) ↔
      ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
    simp only [Fin.sum_univ_two]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v 0, v 1, hv⟩
    · rintro ⟨a, b, hab⟩
      exact ⟨![a, b], by simpa using hab⟩
  rw [hpair, Nat.eq_sq_add_sq_iff]
  constructor
  · intro h p hp hp4
    by_cases hp' : p ∈ n.primeFactors
    · rw [Nat.factorization_def n hp]
      exact h p hp' hp4
    · have hzero : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hzero]
      exact Even.zero
  · intro h p hp hp4
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [← Nat.factorization_def n hprime]
    exact h p hprime hp4

lemma even_factorization_mul_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) {p : ℕ} (hp : p.Prime) :
    Even ((m * n).factorization p) ↔ Even (m.factorization p) ∧ Even (n.factorization p) := by
  rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply]
  by_cases hpm : p ∣ m
  · have hpn : ¬ p ∣ n := by
      intro hpn
      have hpgcd := Nat.dvd_gcd hpm hpn
      rw [hmn.gcd_eq_one] at hpgcd
      exact hp.not_dvd_one hpgcd
    simp [Nat.factorization_eq_zero_of_not_dvd hpn]
  · simp [Nat.factorization_eq_zero_of_not_dvd hpm]

lemma prime_even_factorizations_iff {p : ℕ} (hp : p.Prime) :
    (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (p.factorization q)) ↔ p % 4 ≠ 3 := by
  constructor
  · intro h hmod
    have hself := h p hp hmod
    simp [hp.factorization_self] at hself
  · intro h q hq hmod
    have hne : q ≠ p := fun heq => h (heq ▸ hmod)
    simp [hp.factorization, hne]

lemma count_insert_zero (x : ℕ) :
    Erdos323.f 2 2 x =
      {n : ℕ | 0 < n ∧ n ≤ x ∧
        ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.factorization p)}.ncard + 1 := by
  let B : Set ℕ := {n : ℕ | 0 < n ∧ n ≤ x ∧
    ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.factorization p)}
  have hBfin : B.Finite := (Set.finite_le_nat x).subset fun _ hx => hx.2.1
  have hB0 : 0 ∉ B := fun h => Nat.lt_irrefl 0 h.1
  have hset : {n : ℕ | n ≤ x ∧ ∃ v : Fin 2 → ℕ, n = ∑ i, v i ^ 2} = insert 0 B := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    obtain rfl | hn := n.eq_zero_or_pos
    · exact iff_of_true ⟨Nat.zero_le _, ⟨fun _ => 0, by simp⟩⟩ (Or.inl rfl)
    · simp only [hn.ne', false_or, B, Set.mem_ofPred_eq, hn, true_and, representable_iff]
  unfold Erdos323.f
  rw [hset, Set.ncard_insert_of_notMem hB0 hBfin]

lemma one_isLittleO_scale {c : ℝ} (hc : 0 < c) :
    (fun _ : ℕ => (1 : ℝ)) =o[atTop]
      (fun x : ℕ => c * (x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by
  apply (isLittleO_const_left_of_ne one_ne_zero).2
  have hsqrt : Tendsto (fun x : ℕ => c * Real.sqrt (x : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx
  have hx' : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hx0 : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
  have hspos : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.2 (Real.log_pos hx')
  have hcomparison : c * Real.sqrt (x : ℝ) ≤ c * (x : ℝ) / Real.sqrt (Real.log (x : ℝ)) := by
    apply (le_div_iff₀ hspos).2
    calc
      _ ≤ c * Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_self hx0)) (by positivity)
      _ = c * (x : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hx0]
  exact hcomparison.trans (le_abs_self _)
end OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1
end
-- STEP Erdos323.erdos_323.variants.k_eq_2.R1.H1
example : OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1.H1 := by
  unfold OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos323.erdos_323.variants.k_eq_2.R1.H1
-- STEP Erdos323.erdos_323.variants.k_eq_2.R1.H2
example : OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1.H2 := by
  unfold OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos323.erdos_323.variants.k_eq_2.R1.H2
-- END Erdos323.erdos_323.variants.k_eq_2.R1

-- BEGIN Erdos338.erdos_338.variants.squares.R1
section

-- Reduction Erdos338.erdos_338.variants.squares.R1 of Erdős Problem 338 — squares
-- Credit: @luciusacarr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The squares: order `4`, restricted order `5`

* `H1` is the classical part: the squares are a basis of order exactly `4` (Lagrange's
  four-square theorem, and `8k + 7` is never a sum of at most three squares).
* `H2` is Pall's theorem: every sufficiently large integer is a sum of at most `5` distinct
  squares.  This is the hard part.
* `H3` is the matching lower bound: infinitely many integers (for instance `2 * 4 ^ k`) are not
  sums of at most `4` distinct squares.
-/

namespace OMA.R_Erdos338_erdos_338_variants_squares_R1

open Erdos338

/-- The squares form a basis of order exactly `4`. -/
def H1 : Prop :=
  basisOrder (Set.range fun k : ℕ ↦ k ^ 2) = 4

/-- Pall: every sufficiently large integer is a sum of at most `5` distinct squares. -/
def H2 : Prop :=
  HasRestrictedOrder (Set.range fun k : ℕ ↦ k ^ 2) 5

/-- Not every sufficiently large integer is a sum of at most `4` distinct squares. -/
def H3 : Prop :=
  ¬ HasRestrictedOrder (Set.range fun k : ℕ ↦ k ^ 2) 4

lemma hasRestrictedOrder_mono {A : Set ℕ} {t t' : ℕ} (h : HasRestrictedOrder A t)
    (htt : t ≤ t') : HasRestrictedOrder A t' := by
  unfold HasRestrictedOrder at *
  filter_upwards [h] with m ⟨S, hS, hc, hs⟩
  exact ⟨S, hS, hc.trans htt, hs⟩
end OMA.R_Erdos338_erdos_338_variants_squares_R1
end
-- STEP Erdos338.erdos_338.variants.squares.R1.H1
example : OMA.R_Erdos338_erdos_338_variants_squares_R1.H1 := by
  unfold OMA.R_Erdos338_erdos_338_variants_squares_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos338.erdos_338.variants.squares.R1.H1
-- STEP Erdos338.erdos_338.variants.squares.R1.H2
example : OMA.R_Erdos338_erdos_338_variants_squares_R1.H2 := by
  unfold OMA.R_Erdos338_erdos_338_variants_squares_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos338.erdos_338.variants.squares.R1.H2
-- STEP Erdos338.erdos_338.variants.squares.R1.H3
example : OMA.R_Erdos338_erdos_338_variants_squares_R1.H3 := by
  unfold OMA.R_Erdos338_erdos_338_variants_squares_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos338.erdos_338.variants.squares.R1.H3
-- END Erdos338.erdos_338.variants.squares.R1

-- BEGIN Erdos338.erdos_338.variants.triangular.R1
section

-- Reduction Erdos338.erdos_338.variants.triangular.R1 of Erdős Problem 338 — triangular
-- Credit: @luciusacarr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The triangular numbers: order `3` and restricted order `3`

* `H1` is Schinzel's theorem: every sufficiently large integer is a sum of at most `3` distinct
  triangular numbers.  It also gives order at most `3` (distinct summands are in particular
  summands), so it carries Gauss's Eureka theorem for large integers.
* `H2` is the lower bound: the triangular numbers are not a basis of order `2` (for instance no
  integer `≡ 5 (mod 9)` is a sum of at most two triangular numbers).  This also rules out
  restricted order `2`.
-/

namespace OMA.R_Erdos338_erdos_338_variants_triangular_R1

open Erdos338

/-- Schinzel: every sufficiently large integer is a sum of at most `3` distinct triangular
numbers. -/
def H1 : Prop :=
  HasRestrictedOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) 3

/-- The triangular numbers are not a basis of order `2`. -/
def H2 : Prop :=
  ¬ HasOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) 2

lemma hasOrder_of_hasRestrictedOrder {A : Set ℕ} {t : ℕ} (h : HasRestrictedOrder A t) :
    HasOrder A t := by
  unfold HasRestrictedOrder HasOrder at *
  filter_upwards [h] with m ⟨S, hS, hc, hs⟩
  exact ⟨S.val, hS, hc, by rw [← hs, Finset.sum_eq_multiset_sum, Multiset.map_id']⟩

lemma hasOrder_mono {A : Set ℕ} {h h' : ℕ} (H : HasOrder A h) (hh : h ≤ h') :
    HasOrder A h' := by
  unfold HasOrder at *
  filter_upwards [H] with m ⟨S, hS, hc, hs⟩
  exact ⟨S, hS, hc.trans hh, hs⟩
end OMA.R_Erdos338_erdos_338_variants_triangular_R1
end
-- STEP Erdos338.erdos_338.variants.triangular.R1.H2
example : OMA.R_Erdos338_erdos_338_variants_triangular_R1.H2 := by
  unfold OMA.R_Erdos338_erdos_338_variants_triangular_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos338.erdos_338.variants.triangular.R1.H2
-- END Erdos338.erdos_338.variants.triangular.R1

-- BEGIN Erdos342.erdos_342.parts.ii.R1
section

-- Reduction Erdos342.erdos_342.parts.ii.R1 of Erdős Problem 342 (Part ii)
-- Credit: @Oceanswave

/-!
# Ulam Uniqueness & Quasi-Linear Block-AP Reduction of Erdős Problem 342 (Part ii)

Reduces Erdős Problem 342(ii) (eventual periodicity of the differences `a (n + 1) - a n` of the
Ulam sequence) into two exact, lossless components:
1. `H1`: **Ulam-Sequence Uniqueness & Quasi-Linear Difference Bridge** — proves by strong
   induction from `Erdos342.IsUlamSequence` that the Ulam sequence is unique, and that eventual
   quasi-linearity `a (M + q * p + r) = a (M + r) + q * D` implies eventual `p`-periodicity of
   the integer first differences `a (m + 1) - a m`.
2. `H2`: **Pure-`ℕ` Quasi-Linear Block-AP Core** — eliminates `ℤ`, subtraction, and `Filter.atTop`:
   there exists an Ulam sequence `a` and positive `p, D` plus threshold `M` such that
   `a (M + q * p + r) = a (M + r) + q * D` for all `q, r : ℕ`.
-/

namespace OMA.R_Erdos342_erdos_342_parts_ii_R1

open Filter
open scoped Classical

/-- Ulam-sequence uniqueness and quasi-linear difference bridge: existence of an Ulam sequence
satisfying the pure-`ℕ` quasi-linear block-AP identity `a (M + q * p + r) = a (M + r) + q * D`
implies `Erdos342.erdos_342.parts.ii`. -/
def H1 : Prop :=
  (∃ a : ℕ → ℕ, Erdos342.IsUlamSequence a ∧
    ∃ p M D : ℕ, 0 < p ∧ 0 < D ∧ ∀ q r : ℕ, a (M + q * p + r) = a (M + r) + q * D) →
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →
    let d (n : ℕ) : ℤ := (a (n + 1) : ℤ) - (a n : ℤ)
    ∃ p > 0, ∀ᶠ m in atTop, d (m + p) = d m

/-- Pure-`ℕ` quasi-linear block-AP core: there exists an Ulam sequence `a` and parameters
`p > 0`, `D > 0`, `M` with `a (M + q * p + r) = a (M + r) + q * D` for all `q, r`. -/
def H2 : Prop :=
  ∃ a : ℕ → ℕ, Erdos342.IsUlamSequence a ∧
    ∃ p M D : ℕ, 0 < p ∧ 0 < D ∧ ∀ q r : ℕ, a (M + q * p + r) = a (M + r) + q * D
end OMA.R_Erdos342_erdos_342_parts_ii_R1
end
-- STEP Erdos342.erdos_342.parts.ii.R1.H1
example : OMA.R_Erdos342_erdos_342_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos342_erdos_342_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos342.erdos_342.parts.ii.R1.H1
-- END Erdos342.erdos_342.parts.ii.R1

-- BEGIN Erdos342.erdos_342.parts.iii.R1
section

-- Reduction Erdos342.erdos_342.parts.iii.R1 of Erdős Problem 342 (part iii)
-- Credit: @Oceanswave

/-!
# Reciprocal-Growth Density Reduction of Erdős Problem 342 (part iii, Ulam Sequence)

Reduces Erdős Problem 342 part (iii) (`Set.upperDensity (Set.range a) = 0` for the Ulam sequence)
into two exact, lossless components:
1. `H1`: **Reciprocal-Growth Zero Upper Density Criterion** — every strictly increasing sequence
   `a : ℕ → ℕ` with superlinear growth (`∀ M, ∀ᶠ n, M * n ≤ a n`) has `Set.upperDensity (Set.range a) = 0`.
2. `H2`: **Superlinear Growth of Ulam's Sequence** — every Ulam sequence satisfies
   `∀ M, ∀ᶠ n, M * n ≤ a n`.
-/

namespace OMA.R_Erdos342_erdos_342_parts_iii_R1

open Filter
open scoped Classical

/-- Reciprocal-growth zero upper density criterion: any strictly increasing sequence `a : ℕ → ℕ`
that eventually exceeds every linear multiple `M * n` has upper density `0`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a →
    (∀ M : ℕ, ∀ᶠ n : ℕ in atTop, M * n ≤ a n) →
    Set.upperDensity (Set.range a) = 0

/-- Superlinear growth of Ulam's sequence: for every `M : ℕ`, eventually `M * n ≤ a n`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →
    ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, M * n ≤ a n

lemma ulam_strictMono {a : ℕ → ℕ} (ha : Erdos342.IsUlamSequence a) : StrictMono a := by
  obtain ⟨ha0, ha1, hstep⟩ := ha
  refine strictMono_nat_of_lt_succ fun n => ?_
  cases n with
  | zero => rw [ha0, ha1]; decide
  | succ m => exact (hstep (m + 2) (by omega)).1
end OMA.R_Erdos342_erdos_342_parts_iii_R1
end
-- STEP Erdos342.erdos_342.parts.iii.R1.H1
example : OMA.R_Erdos342_erdos_342_parts_iii_R1.H1 := by
  unfold OMA.R_Erdos342_erdos_342_parts_iii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos342.erdos_342.parts.iii.R1.H1
-- END Erdos342.erdos_342.parts.iii.R1

-- BEGIN Erdos344.erdos_344.variants.sqrt_two.R1
section

/-!
Replace the real-valued counting condition by a quadratic bound on the
increasing enumeration. Finite subset-sum progressions of arbitrary length
with bounded starts and differences imply an infinite progression.
-/

open Filter Finset

namespace OMA.R_Erdos344_erdos_344_variants_sqrt_two_R1

def H1 : Prop :=
  ∀ A : Set ℕ, (∀ᶠ N : ℕ in atTop, Real.sqrt (2 * N) ≤ A.countUpTo N) →
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, a n ∈ A ∧ 0 < a n) ∧
      (∀ᶠ n : ℕ in atTop, 2 * a n ≤ n ^ 2 + 2)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → (∀ n, 0 < a n) →
    (∀ᶠ n : ℕ in atTop, 2 * a n ≤ n ^ 2 + 2) →
    ∃ C : ℕ, ∀ k : ℕ, ∃ M b d : ℕ, b ≤ C ∧ 0 < d ∧ d ≤ C ∧
      (∀ j ≤ k, b + j * d ∈ subsetSums (a '' Set.Iio M))

section Proof
end Proof
end OMA.R_Erdos344_erdos_344_variants_sqrt_two_R1
end
-- STEP Erdos344.erdos_344.variants.sqrt_two.R1.H1
example : OMA.R_Erdos344_erdos_344_variants_sqrt_two_R1.H1 := by
  unfold OMA.R_Erdos344_erdos_344_variants_sqrt_two_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos344.erdos_344.variants.sqrt_two.R1.H1
-- END Erdos344.erdos_344.variants.sqrt_two.R1

-- BEGIN Erdos352.erdos_352.R1
section

/-! Reduction by invariant mass. H1 is the outstanding absolute-volume estimate
for universally mean-null triangle-avoiders with gaps in, or no bounded interval for, their vertical projection. H3 handles full interval projections. The companion proof establishes
H2 for sets of positive mass with no measurability assumption. -/
open Affine EuclideanGeometry
open scoped ProbabilityTheory

namespace OMA.R_Erdos352_erdos_352_R1

def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ A : Set ℝ², MeasurableSet A →
    ¬ (let bd := fun f : ℝ × ℝ → ℝ => ∃ C : ℝ, ∀ x, |f x| ≤ C
      ∃ m : (ℝ × ℝ → ℝ) → ℝ,
        (∀ a : ℝ, m (fun _ => a) = a) ∧
        (∀ f g, bd f → bd g → m (fun x => f x + g x) = m f + m g) ∧
        (∀ (a : ℝ) f, bd f → m (fun x => a * f x) = a * m f) ∧
        (∀ f g, bd f → bd g → (∀ x, f x ≤ g x) → m f ≤ m g) ∧
        (∀ u v f, bd f → m (fun x => f (x.1 + u, x.2 + v)) = m f) ∧
        0 < m (fun x => A.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 ![x.1,x.2]))) →
    ¬ (∃ lo hi : ℝ, lo < hi ∧
      (∀ p ∈ A, p 1 ∈ Set.Icc lo hi) ∧
      ∀ y ∈ Set.Ioo lo hi, ∃ x : ℝ, WithLp.toLp 2 ![x,y] ∈ A) →
    ¬ (∃ t : Affine.Triangle ℝ ℝ², (∀ i : Fin 3, t.points i ∈ A) ∧
        triangle_area (t.points 0) (t.points 1) (t.points 2) = 1) → ℙ A < c.toEReal

def H2 : Prop :=
  ∀ A : Set ℝ², (let bd := fun f : ℝ × ℝ → ℝ => ∃ C : ℝ, ∀ x, |f x| ≤ C
      ∃ m : (ℝ × ℝ → ℝ) → ℝ,
        (∀ a : ℝ, m (fun _ => a) = a) ∧
        (∀ f g, bd f → bd g → m (fun x => f x + g x) = m f + m g) ∧
        (∀ (a : ℝ) f, bd f → m (fun x => a * f x) = a * m f) ∧
        (∀ f g, bd f → bd g → (∀ x, f x ≤ g x) → m f ≤ m g) ∧
        (∀ u v f, bd f → m (fun x => f (x.1 + u, x.2 + v)) = m f) ∧
        0 < m (fun x => A.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 ![x.1,x.2]))) →
    ∀ a : ℝ, 0 < a → ∃ t : Affine.Triangle ℝ ℝ², (∀ i : Fin 3, t.points i ∈ A) ∧
        triangle_area (t.points 0) (t.points 1) (t.points 2) = a

def H3 : Prop :=
  ∀ A : Set ℝ², MeasurableSet A → (∃ lo hi : ℝ, lo < hi ∧
      (∀ p ∈ A, p 1 ∈ Set.Icc lo hi) ∧
      ∀ y ∈ Set.Ioo lo hi, ∃ x : ℝ, WithLp.toLp 2 ![x,y] ∈ A) →
    4 < ℙ A → ∃ t : Affine.Triangle ℝ ℝ², (∀ i : Fin 3, t.points i ∈ A) ∧
        triangle_area (t.points 0) (t.points 1) (t.points 2) = 1
end OMA.R_Erdos352_erdos_352_R1
end
-- STEP Erdos352.erdos_352.R1.H2
example : OMA.R_Erdos352_erdos_352_R1.H2 := by
  unfold OMA.R_Erdos352_erdos_352_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos352.erdos_352.R1.H2
-- STEP Erdos352.erdos_352.R1.H3
example : OMA.R_Erdos352_erdos_352_R1.H3 := by
  unfold OMA.R_Erdos352_erdos_352_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos352.erdos_352.R1.H3
-- END Erdos352.erdos_352.R1

-- BEGIN Erdos352.erdos_352.R1.H1.R1
section

/-! Erdős 352, residual H1. The remaining finite problem concerns sparse integer
sets having a determinant above the target. H2 bounds all clouds on the low
side. H3 transfers a measurable counterexample to a cloud with an explicit
determinant margin. H4 counts the translations of a three-point pattern lost
to holes in a rectangular window, following the g4 array argument. -/

open MeasureTheory Affine EuclideanGeometry
open scoped ENNReal EuclideanGeometry

namespace OMA.R_Erdos352_erdos_352_R1_H1_R1

def H1 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∃ B : ℕ, ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, 2*(m:ℤ)^2 < det p q r) →
    (∀ (lo hi u v : ℤ × ℤ), |u.1*v.2-u.2*v.1-2*(m:ℤ)^2| ≤ span u →
      let W := Finset.Icc lo hi
      (W.filter (fun x => x+u ∈ W ∧ x+v ∈ W)).card ≤ 3*(W \ S).card) →
    S.card ≤ B*m^2

def H2 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, det p q r ≤ 2*(m:ℤ)^2) →
    S.card ≤ 16*m^2

def H3 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∀ A : Set ℝ², MeasurableSet A → ¬ (∃ t : Affine.Triangle ℝ ℝ², (∀ i : Fin 3, t.points i ∈ A) ∧
      triangle_area (t.points 0) (t.points 1) (t.points 2) = 1) →
    ∀ B : ℕ, (B : ℝ≥0∞) < volume A →
    ∃ m : ℕ, 0 < m ∧ ∃ S : Finset (ℤ × ℤ), B*m^2 < S.card ∧ (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|)

def H4 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ), (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) → (∀ (lo hi u v : ℤ × ℤ), |u.1*v.2-u.2*v.1-2*(m:ℤ)^2| ≤ span u →
      let W := Finset.Icc lo hi
      (W.filter (fun x => x+u ∈ W ∧ x+v ∈ W)).card ≤ 3*(W \ S).card)
end OMA.R_Erdos352_erdos_352_R1_H1_R1
end
-- STEP Erdos352.erdos_352.R1.H1.R1.H2
example : OMA.R_Erdos352_erdos_352_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos352_erdos_352_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos352.erdos_352.R1.H1.R1.H2
-- STEP Erdos352.erdos_352.R1.H1.R1.H3
example : OMA.R_Erdos352_erdos_352_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos352_erdos_352_R1_H1_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos352.erdos_352.R1.H1.R1.H3
-- STEP Erdos352.erdos_352.R1.H1.R1.H4
example : OMA.R_Erdos352_erdos_352_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos352_erdos_352_R1_H1_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos352.erdos_352.R1.H1.R1.H4
-- END Erdos352.erdos_352.R1.H1.R1

-- BEGIN Erdos357.erdos_357.variants.infinite_set_sum.R1
section

/-!
Merging successive terms in Erdős 357. The cut points need only be strictly
increasing, so the same theorem applies when block lengths change between epochs.
Any initial segment before the first cut point is discarded. Empty index intervals
are included as required by the pinned definition of HasDistinctSums.
-/

namespace Erdos357ReductionLemmas

variable {α : Type*} [AddCommMonoid α]

private theorem join_intervals (f : ℕ → α) {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    (∑ i ∈ Finset.Ico l m, f i) + (∑ i ∈ Finset.Ico m r, f i) =
      ∑ i ∈ Finset.Ico l r, f i := by
  have hdis : Disjoint (Finset.Ico l m) (Finset.Ico m r) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hj).1) (Finset.mem_Ico.mp hi).2
  have hunion : Finset.Ico l m ∪ Finset.Ico m r = Finset.Ico l r := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  rw [← Finset.sum_union hdis, hunion]

theorem sum_blocks (a : ℕ → α) {cut : ℕ → ℕ} (hc : StrictMono cut)
    {l r : ℕ} (hlr : l ≤ r) :
    (∑ j ∈ Finset.Ico l r, (fun j : ℕ => ∑ i ∈ Finset.Ico (cut j) (cut (j+1)), a i) j) =
      ∑ i ∈ Finset.Ico (cut l) (cut r), a i := by
  induction r, hlr using Nat.le_induction with
  | base => simp
  | succ r hlr ih =>
    have hsingle : Finset.Ico r (r + 1) = {r} := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    calc
      _ = (∑ j ∈ Finset.Ico l r, (fun j : ℕ => ∑ i ∈ Finset.Ico (cut j) (cut (j+1)), a i) j) +
          (∑ j ∈ Finset.Ico r (r + 1), (fun j : ℕ => ∑ i ∈ Finset.Ico (cut j) (cut (j+1)), a i) j) :=
        (join_intervals _ hlr (Nat.le_succ r)).symm
      _ = (∑ i ∈ Finset.Ico (cut l) (cut r), a i) +
          (∑ i ∈ Finset.Ico (cut r) (cut (r + 1)), a i) := by
        simp only [ih, hsingle, Finset.sum_singleton]
      _ = _ := join_intervals _ (hc.monotone hlr) (hc.monotone (Nat.le_succ r))

private theorem connected_interval (l r : ℕ) :
    ((Finset.Ico l r : Finset ℕ) : Set ℕ).OrdConnected := by
  constructor
  intro x hx z hz y hy
  change x ∈ Finset.Ico l r at hx
  change z ∈ Finset.Ico l r at hz
  change y ∈ Finset.Ico l r
  exact Finset.mem_Ico.mpr
    ⟨le_trans (Finset.mem_Ico.mp hx).1 hy.1, lt_of_le_of_lt hy.2 (Finset.mem_Ico.mp hz).2⟩

private theorem interval_of_connected (J : Finset ℕ) (hJ : (J : Set ℕ).OrdConnected) :
    ∃ l r : ℕ, l ≤ r ∧ J = Finset.Ico l r := by
  by_cases hne : J.Nonempty
  · let l := J.min' hne
    let m := J.max' hne
    have hl : l ∈ J := J.min'_mem hne
    have hm : m ∈ J := J.max'_mem hne
    have hlm : l ≤ m := J.min'_le m hm
    refine ⟨l, m + 1, by omega, ?_⟩
    ext i
    constructor
    · intro hi
      exact Finset.mem_Ico.mpr ⟨J.min'_le i hi, Nat.lt_succ_of_le (J.le_max' i hi)⟩
    · intro hi
      obtain ⟨hli, him⟩ := Finset.mem_Ico.mp hi
      rcases hJ with ⟨hconv⟩
      exact hconv hl hm ⟨hli, by omega⟩
  · exact ⟨0, 0, le_rfl, by simp [Finset.not_nonempty_iff_eq_empty.mp hne]⟩

theorem hasDistinctSums_blockSum {a : ℕ → α} (ha : Erdos357.HasDistinctSums a)
    {cut : ℕ → ℕ} (hc : StrictMono cut) : Erdos357.HasDistinctSums ((fun j : ℕ => ∑ i ∈ Finset.Ico (cut j) (cut (j+1)), a i)) := by
  intro J hJ K hK heq
  obtain ⟨l, r, hlr, rfl⟩ := interval_of_connected J hJ
  obtain ⟨s, t, hst, rfl⟩ := interval_of_connected K hK
  have hsum : (∑ i ∈ Finset.Ico (cut l) (cut r), a i) =
      ∑ i ∈ Finset.Ico (cut s) (cut t), a i :=
    (sum_blocks a hc hlr).symm.trans (heq.trans (sum_blocks a hc hst))
  have hsets : Finset.Ico (cut l) (cut r) = Finset.Ico (cut s) (cut t) :=
    ha (connected_interval _ _) (connected_interval _ _) hsum
  ext i
  have hi : cut i ∈ Finset.Ico (cut l) (cut r) ↔ cut i ∈ Finset.Ico (cut s) (cut t) := by
    rw [hsets]
  simpa only [Finset.mem_Ico, hc.le_iff_le, hc.lt_iff_lt] using hi

end Erdos357ReductionLemmas


namespace OMA.R_Erdos357_erdos_357_variants_infinite_set_sum_R1

/-
Source: https://www.erdosproblems.com/357
Credit: @dwilfand-sys

A divergent positive decreasing reciprocal series stays divergent after any
fixed grouping of a tail. Successive finite groups of sizes 1, 2, ... can
therefore give a divergent coarsening with gaps growing to infinity. H1
isolates this real-analysis lemma, independent of distinct interval sums.
H2 is the remaining open conjecture restricted to sequences whose successive gaps tend to infinity.
-/

private theorem positive_terms {A : ℕ → ℕ} (h : Erdos357.HasDistinctSums A) (i : ℕ) :
    0 < A i := by
  by_contra! hzero
  have hz : A i = 0 := by omega
  have hempty : (((∅ : Finset ℕ) : Set ℕ)).OrdConnected := by
    constructor
    intro x hx
    change x ∈ (∅ : Finset ℕ) at hx
    simp at hx
  have hsingle : ((({i} : Finset ℕ) : Set ℕ)).OrdConnected := by
    constructor
    intro x hx z hz y hy
    have hx' : x = i := Finset.mem_singleton.mp hx
    have hz' : z = i := Finset.mem_singleton.mp hz
    apply Finset.mem_singleton.mpr
    obtain ⟨hxy, hyz⟩ := hy
    omega
  have hclash : (∅ : Finset ℕ) = {i} := h hempty hsingle (by simp [hz])
  have hi : i ∈ (∅ : Finset ℕ) := by rw [hclash]; simp
  simp at hi

def H1 : Prop := ∀ A : ℕ → ℕ, StrictMono A → (∀ j, 0 < A j) →
  ¬ Summable (fun j => (1 : ℝ) / A j) →
  ∃ cut : ℕ → ℕ,
    let B := fun j : ℕ => ∑ i ∈ Finset.Ico (cut j) (cut (j+1)), A i
    StrictMono cut ∧ StrictMono B ∧
      (∀ d : ℕ, ∃ n : ℕ, ∀ j ≥ n, d ≤ B (j+1) - B j) ∧
      ¬ Summable (fun j => (1 : ℝ) / B j)

def H2 : Prop := ∀ B : ℕ → ℕ, StrictMono B → Erdos357.HasDistinctSums B →
  (∀ d : ℕ, ∃ n : ℕ, ∀ j ≥ n, d ≤ B (j+1) - B j) →
  Summable (fun j => (1 : ℝ) / B j)
end OMA.R_Erdos357_erdos_357_variants_infinite_set_sum_R1
end
-- STEP Erdos357.erdos_357.variants.infinite_set_sum.R1.H1
example : OMA.R_Erdos357_erdos_357_variants_infinite_set_sum_R1.H1 := by
  unfold OMA.R_Erdos357_erdos_357_variants_infinite_set_sum_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos357.erdos_357.variants.infinite_set_sum.R1.H1
-- END Erdos357.erdos_357.variants.infinite_set_sum.R1

-- BEGIN Erdos357.erdos_357.variants.monotone.parts.i.R1
section

-- Reduction Erdos357.erdos_357.variants.monotone.parts.i.R1 of Erdős problem 357 (monotone variant)
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The monotone variant of Erdős 357 is the strict problem

`h n` is the largest `k` with integers `1 ≤ a_1 ≤ … ≤ a_k ≤ n` whose sums over intervals of
consecutive indices are all distinct; `f n` is the same with `a_1 < … < a_k`.

* `H1` is the statement of the main open problem `Erdos357.erdos_357.parts.i`: `f n = o(n)`.
  It is the only open input.
* `H2` says `h n = f n`. It is elementary: a singleton `{i}` is an interval of indices, so distinct
  interval sums force `a` to be injective, and a monotone injective sequence is strictly monotone.
  Hence the two sets of admissible `k` coincide.

This is a structural identification of the variant with the main problem, not a weakening of it:
by `H2` the target and `H1` are equivalent.
-/

namespace OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1

open Filter Asymptotics

/-- Erdős 357, part (i): `f n = o(n)` for strictly increasing sequences. -/
def H1 : Prop :=
  (fun n ↦ (Erdos357.f n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ))

/-- Monotone sequences with distinct interval sums are strictly monotone, so `h = f`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos357.h n = Erdos357.f n
end OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1
end
-- STEP Erdos357.erdos_357.variants.monotone.parts.i.R1.H2
example : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1.H2 := by
  unfold OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos357.erdos_357.variants.monotone.parts.i.R1.H2
-- END Erdos357.erdos_357.variants.monotone.parts.i.R1

-- BEGIN Erdos358.erdos_358.variants.prime_set_density_representation.R1
section

/-! A finite family of dyadic prime intervals, and a sufficient bound on repeated sums. -/

namespace OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1

open Filter Finset

/-- An explicit, weak Chebyshev upper bound on a prime of dyadic index. -/
def H1 : Prop := ∀ s : ℕ, Nat.nth Nat.Prime (2^s) ≤ 16 * (s+1) * 2^s

/-- On arbitrarily high scales, at least half of the sampled prime intervals have
a sum which occurs at most a fixed number of times within that sample. -/
def H2 : Prop :=
  let blocks (k : ℕ) : Finset (ℕ × ℕ) :=
    (range k).biUnion fun j => (Ico (2^j) (2^(j+1))) ×ˢ (range (2^(2*k-j)))
  let value (b : ℕ × ℕ) := ∑ i ∈ Icc (b.2+1) (b.2+b.1), Nat.nth Nat.Prime i
  let crowded (k B : ℕ) := (blocks k).filter fun b =>
    B < ((blocks k).filter fun c => value c = value b).card
  ∃ B : ℕ, 0 < B ∧ ∃ᶠ k : ℕ in atTop,
  2 * (crowded k B).card ≤ (blocks k).card

theorem blocks_card (k : ℕ) : ((range k).biUnion (fun j => (Ico (2^j) (2^(j+1))) ×ˢ (range (2^(2*k-j))))).card = k * 2^(2*k) := by
  classical
  rw [card_biUnion]
  · calc
      _ = ∑ _j ∈ range k, 2^(2*k) := by
        apply sum_congr rfl
        intro j hj
        have h := mem_range.mp hj
        simp only [card_product, Nat.card_Ico, card_range, pow_succ]
        rw [show 2^j*2-2^j=2^j by omega, ← pow_add]
        congr 1; omega
      _ = _ := by simp
  · intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    have h := mem_Ico.mp (mem_product.mp hb).1
    have h' := mem_Ico.mp (mem_product.mp hb').1
    rcases lt_or_gt_of_ne hne with hij|hji
    · have hp : (2:ℕ)^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) hij
      omega
    · have hp : (2:ℕ)^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) hji
      omega

theorem value_bound (hp : H1) {k : ℕ} {b : ℕ × ℕ} (hb : b ∈ ((range k).biUnion (fun j => (Ico (2^j) (2^(j+1))) ×ˢ (range (2^(2*k-j)))))) :
    (∑ i ∈ Icc (b.2+1) (b.2+b.1), Nat.nth Nat.Prime i) ≤ 256 * k * 2^(2*k) := by
  obtain ⟨j,hj,hs⟩ := mem_biUnion.mp hb
  have hjk := mem_range.mp hj
  have hl := mem_Ico.mp (mem_product.mp hs).1
  have ha := mem_range.mp (mem_product.mp hs).2
  let d := 2*k-j
  have hjd : j+1 ≤ d := by dsimp [d]; omega
  have hld : (2:ℕ)^(j+1) ≤ 2^d := Nat.pow_le_pow_right (by decide) hjd
  have hend : b.2+b.1 ≤ 2^(d+1) := by rw [pow_succ]; change b.2 < 2^d at ha; omega
  have hprime (i : ℕ) (hi : i ∈ Icc (b.2+1) (b.2+b.1)) :
      Nat.nth Nat.Prime i ≤ 16*(d+2)*2^(d+1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone ((mem_Icc.mp hi).2.trans hend) |>.trans (hp (d+1))
  calc
    _ ≤ ∑ _i ∈ Icc (b.2+1) (b.2+b.1), 16*(d+2)*2^(d+1) := sum_le_sum hprime
    _ = b.1 * (16*(d+2)*2^(d+1)) := by simp
    _ ≤ 2^(j+1) * (16*(d+2)*2^(d+1)) := Nat.mul_le_mul_right _ hl.2.le
    _ = 64*(d+2)*2^(2*k) := by
        have hpow : 2^(j+d) = (2:ℕ)^(2*k) := by congr 1; dsimp [d]; omega
        rw [← hpow,pow_add,pow_succ,pow_succ]; ring
    _ ≤ 256*k*2^(2*k) := by
        apply Nat.mul_le_mul_right
        dsimp [d]; omega

theorem belongs {k : ℕ} {b : ℕ × ℕ} (hb : b ∈ ((range k).biUnion (fun j => (Ico (2^j) (2^(j+1))) ×ˢ (range (2^(2*k-j)))))) :
    (Erdos358.intervalRepresentations (Nat.nth Nat.Prime) ((∑ i ∈ Icc (b.2+1) (b.2+b.1), Nat.nth Nat.Prime i))).Nonempty := by
  obtain ⟨j,_,hs⟩ := mem_biUnion.mp hb
  have h := (mem_Ico.mp (mem_product.mp hs).1).1
  have : 0 < (2:ℕ)^j := by positivity
  exact ⟨(b.2+1,b.2+b.1), by exact ⟨by omega, by omega, rfl⟩⟩

theorem light_bound {α : Type*} [DecidableEq α] (D : Finset α) (value : α → ℕ) (B : ℕ) :
    (D \ (D.filter fun b => B < (D.filter fun c => value c = value b).card)).card ≤ B * (D.image value).card := by
  classical
  let L := D \ (D.filter fun b => B < (D.filter fun c => value c = value b).card)
  let V := D.image value
  have sub : L ⊆ D := sdiff_subset
  change L.card ≤ B * V.card
  calc
    _ = ∑ n ∈ V, (L.filter (fun b => value b = n)).card :=
        card_eq_sum_card_fiberwise (fun b hb => mem_image_of_mem _ (sub hb))
    _ ≤ ∑ _n ∈ V, B := by
      apply sum_le_sum
      intro n _
      by_cases h : (L.filter (fun b => value b = n)).Nonempty
      · obtain ⟨b,hb⟩ := h
        obtain ⟨hb,hen⟩ := mem_filter.mp hb
        have hn := (mem_sdiff.mp hb).2
        have hle : (D.filter fun c => value c = n).card ≤ B := by
          by_contra! hcontr
          apply hn
          exact mem_filter.mpr ⟨sub hb,hen ▸ hcontr⟩
        exact (card_le_card (filter_subset_filter _ sub)).trans hle
      · rw [not_nonempty_iff_eq_empty.mp h]; simp
    _ = _ := by simp [Nat.mul_comm]
end OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1
end
-- STEP Erdos358.erdos_358.variants.prime_set_density_representation.R1.H1
example : OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1.H1 := by
  unfold OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos358.erdos_358.variants.prime_set_density_representation.R1.H1
-- END Erdos358.erdos_358.variants.prime_set_density_representation.R1
