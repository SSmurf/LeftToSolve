import Mathlib
import FormalConjectures.ErdosProblems.«359»
import FormalConjectures.ErdosProblems.«360»
import FormalConjectures.ErdosProblems.«364»
import FormalConjectures.ErdosProblems.«365»
import FormalConjectures.ErdosProblems.«366»
import FormalConjectures.ErdosProblems.«367»
import FormalConjectures.ErdosProblems.«368»
import FormalConjectures.ErdosProblems.«36»
import FormalConjectures.ErdosProblems.«372»
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option maxHeartbeats 40000

-- BEGIN Erdos359.erdos_359.parts.i.R1
section

-- Reduction Erdos359.erdos_359.parts.i.R1 of Erdős Problem 359 (part i)
-- Credit: @Oceanswave

/-!
# Dyadic-Subsequence & Pure-`ℕ` Monotone Reduction of Erdős Problem 359 (part i)

Reduces Erdős Problem 359 part (i)
(`∀ A : ℕ → ℕ, IsGoodFor A 1 → atTop.Tendsto (fun k ↦ (A k : ℝ) / k) atTop`) into two exact,
lossless components:
1. `H1`: **Monotone Dyadic-Interval Squeezing Bridge** — exploits strict monotonicity of `A` from
   `IsGoodFor A 1` to bound `A k / k ≥ A (2 ^ m) / (2 * 2 ^ m)` across each dyadic block
   `2 ^ m ≤ k < 2 ^ (m + 1)` (with `m = Nat.log 2 k`), lifting pure-`ℕ` lower bounds
   `M * 2 ^ m ≤ A (2 ^ m)` along the exponentially sparse dyadic subsequence into full divergence
   `A k / k → ∞`.
2. `H2`: **Pure-`ℕ` Dyadic-Subsequence Growth Core** — eliminates `ℝ`, division, `Tendsto`, and
   all non-dyadic indices completely: for every `A` with `IsGoodFor A 1` and every `M : ℕ`,
   eventually `M * 2 ^ m ≤ A (2 ^ m)`.
-/

namespace OMA.R_Erdos359_erdos_359_parts_i_R1

open Filter

/-- Monotone dyadic-interval squeezing bridge: pure-`ℕ` lower bounds along `k = 2 ^ m` imply
`Erdos359.erdos_359.parts.i`. -/
def H1 : Prop :=
  (∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ M : ℕ, ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
    M * 2 ^ m ≤ A (2 ^ m)) →
  ∀ (A : ℕ → ℕ), Erdos359.IsGoodFor A 1 → atTop.Tendsto (fun k ↦ (A k : ℝ) / k) atTop

/-- Pure-`ℕ` dyadic-subsequence growth core: for every `A` satisfying `Erdos359.IsGoodFor A 1`
and every `M : ℕ`, for all sufficiently large `m`, `M * 2 ^ m ≤ A (2 ^ m)`. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ M : ℕ, ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
    M * 2 ^ m ≤ A (2 ^ m)
end OMA.R_Erdos359_erdos_359_parts_i_R1
end
-- STEP Erdos359.erdos_359.parts.i.R1.H1
example : OMA.R_Erdos359_erdos_359_parts_i_R1.H1 := by
  unfold OMA.R_Erdos359_erdos_359_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos359.erdos_359.parts.i.R1.H1
-- END Erdos359.erdos_359.parts.i.R1

-- BEGIN Erdos359.erdos_359.parts.ii.R1
section

-- Reduction Erdos359.erdos_359.parts.ii.R1 of Erdős Problem 359 (part ii)
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Power-Lifting & `rpow`-Free Reduction of Erdős Problem 359 (part ii)

Reduces Erdős Problem 359 part (ii)
(`∀ A, IsGoodFor A 1 → ∀ c > 0, Tendsto (fun k => (A k : ℝ) / k ^ (1 + c)) atTop (nhds 0)`)
into two exact, lossless components:
1. `H1`: **Reciprocal-Exponent Squeezing & `rpow`-Limit Bridge** — picks an integer `r ≥ 1` with
   `1 / r ≤ c / 2`, converts pure-`ℕ` bounds `(A k) ^ r ≤ k ^ (r + 1)` into
   `0 ≤ (A k : ℝ) / k ^ (1 + c) ≤ (k : ℝ) ^ (-(c / 2))`, and squeezes to `0` using
   `tendsto_rpow_neg_atTop`.
2. `H2`: **Pure-`ℕ` MacMahon-Sequence Power-Bound Core** — eliminates `c : ℝ`, `Real.rpow`,
   `Tendsto`, `nhds`, `ℝ`, and division completely: for every `A` satisfying `IsGoodFor A 1`
   and every `r ≥ 1`, eventually `(A k) ^ r ≤ k ^ (r + 1)`.
-/

namespace OMA.R_Erdos359_erdos_359_parts_ii_R1

open Filter

/-- Reciprocal-exponent squeezing and `rpow`-limit bridge: pure-`ℕ` power bounds `(A k) ^ r ≤ k ^ (r + 1)`
imply `Erdos359.erdos_359.parts.ii`. -/
def H1 : Prop :=
  (∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ r : ℕ, 1 ≤ r →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (A k) ^ r ≤ k ^ (r + 1)) →
  ∀ (A : ℕ → ℕ), Erdos359.IsGoodFor A 1 → ∀ c : ℝ, 0 < c →
    atTop.Tendsto (fun k ↦ (A k : ℝ) / (k : ℝ) ^ (1 + c)) (nhds 0)

/-- Pure-`ℕ` MacMahon-sequence power-bound core: for every `A` satisfying `Erdos359.IsGoodFor A 1`
and every `r ≥ 1`, for all sufficiently large `k`, `(A k) ^ r ≤ k ^ (r + 1)`. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ r : ℕ, 1 ≤ r →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (A k) ^ r ≤ k ^ (r + 1)
end OMA.R_Erdos359_erdos_359_parts_ii_R1
end
-- STEP Erdos359.erdos_359.parts.ii.R1.H1
example : OMA.R_Erdos359_erdos_359_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos359_erdos_359_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos359.erdos_359.parts.ii.R1.H1
-- END Erdos359.erdos_359.parts.ii.R1

-- BEGIN Erdos36.minimum_overlap.variants.lower.white_2022.R1
section

-- Reduction Erdos36.minimum_overlap.variants.lower.white_2022.R1 of Erdős Problem 36 — white 2022
-- Credit: @ivillar
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
White (arXiv 2201.05704, Theorem 1) proves his bound for the function form of the minimum
overlap problem due to Moser, Murdeshwar and Swinnerton-Dyer: for measurable f from [-1,1] to
[0,1] with integral 1 and g = 1 - f on [-1,1], the overlap integral of f(t) g(x+t) over t is at
least 0.379005 for some x. This is `H1`. The statement about partitions of {1,...,2n} follows
from the elementary half of the Swinnerton-Dyer correspondence, split here into two steps.
`H3`: the step function of a partition (A,B) has overlap function at most 1/n times the
piecewise linear interpolation of the discrete overlap counts, written as a sum of tent
functions over A x B. `H2`: that interpolation never exceeds the maximum overlap.
-/

namespace OMA.R_Erdos36_minimum_overlap_variants_lower_white_2022_R1

open Filter MeasureTheory

/-- White's theorem for the function form of the minimum overlap problem. -/
def H1 : Prop := ∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 ≤ f t ∧ f t ≤ 1) →
  (∫ t in (-1 : ℝ)..1, f t) = 1 →
  ∃ x : ℝ, (0.379005 : ℝ) ≤
    ∫ t in (-1 : ℝ)..1, f t * (Set.Icc (-1 : ℝ) 1).indicator (fun y => 1 - f y) (x + t)

/-- The tent interpolation of the overlap counts is at most the maximum overlap. -/
def H2 : Prop := ∀ (A B : Finset ℤ) (y : ℝ),
  ∑ p ∈ A ×ˢ B, max 0 (1 - |((p.2 - p.1 : ℤ) : ℝ) - y|) ≤ (Erdos36.MaxOverlap A B : ℝ)

/-- The step function of a partition has overlap function at most the tent interpolation
divided by n. -/
def H3 : Prop := ∀ (n : ℕ), 0 < n → ∀ A B : Finset ℤ, Disjoint A B →
  A ∪ B = Finset.Icc (1 : ℤ) (2 * n) → A.card = B.card →
  ∃ f : ℝ → ℝ, Measurable f ∧ (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧ (∫ t in (-1 : ℝ)..1, f t) = 1 ∧
    ∀ x : ℝ,
      (∫ t in (-1 : ℝ)..1, f t * (Set.Icc (-1 : ℝ) 1).indicator (fun y => 1 - f y) (x + t)) ≤
        (∑ p ∈ A ×ˢ B, max 0 (1 - |((p.2 - p.1 : ℤ) : ℝ) - n * x|)) / n

lemma overlap_le_card (A B : Finset ℤ) (k : ℤ) : Erdos36.Overlap A B k ≤ A.card := by
  unfold Erdos36.Overlap
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · have hp2 := (Finset.mem_filter.mp hp).2
    have hq2 := (Finset.mem_filter.mp hq).2
    exact Prod.ext h (by omega)

lemma maxOverlap_le_card (A B : Finset ℤ) : Erdos36.MaxOverlap A B ≤ A.card :=
  ciSup_le fun k => overlap_le_card A B k

lemma card_left {n : ℕ} {A B : Finset ℤ} (hd : Disjoint A B)
    (hu : A ∪ B = Finset.Icc (1 : ℤ) (2 * n)) (hc : A.card = B.card) : A.card = n := by
  have h1 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hd
  rw [hu, Int.card_Icc] at h1
  omega

lemma exists_min (n : ℕ) : ∃ A B : Finset ℤ, Disjoint A B ∧
    A ∪ B = Finset.Icc (1 : ℤ) (2 * n) ∧ A.card = B.card ∧
    Erdos36.MaxOverlap A B = Erdos36.M n := by
  have hne : {x : ℕ | ∃ (A : Finset ℤ) (B : Finset ℤ) (_ : Disjoint A B)
      (_ : A ∪ B = Finset.Icc (1 : ℤ) (2 * n)) (_ : A.card = B.card),
      Erdos36.MaxOverlap A B = x}.Nonempty := by
    refine ⟨_, Finset.Icc 1 n, Finset.Icc (n + 1) (2 * n), ?_, ?_, ?_, rfl⟩
    · rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_Icc] at ha hb
      omega
    · ext a
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    · rw [Int.card_Icc, Int.card_Icc]
      omega
  obtain ⟨A, B, hd, hu, hc, hm⟩ := Nat.sInf_mem hne
  exact ⟨A, B, hd, hu, hc, hm⟩
end OMA.R_Erdos36_minimum_overlap_variants_lower_white_2022_R1
end
-- STEP Erdos36.minimum_overlap.variants.lower.white_2022.R1.H1
example : OMA.R_Erdos36_minimum_overlap_variants_lower_white_2022_R1.H1 := by
  unfold OMA.R_Erdos36_minimum_overlap_variants_lower_white_2022_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos36.minimum_overlap.variants.lower.white_2022.R1.H1
-- STEP Erdos36.minimum_overlap.variants.lower.white_2022.R1.H2
example : OMA.R_Erdos36_minimum_overlap_variants_lower_white_2022_R1.H2 := by
  unfold OMA.R_Erdos36_minimum_overlap_variants_lower_white_2022_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos36.minimum_overlap.variants.lower.white_2022.R1.H2
-- STEP Erdos36.minimum_overlap.variants.lower.white_2022.R1.H3
example : OMA.R_Erdos36_minimum_overlap_variants_lower_white_2022_R1.H3 := by
  unfold OMA.R_Erdos36_minimum_overlap_variants_lower_white_2022_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos36.minimum_overlap.variants.lower.white_2022.R1.H3
-- END Erdos36.minimum_overlap.variants.lower.white_2022.R1

-- BEGIN Erdos360.erdos_360.variants.alon_erdos.R1
section

/-!
# Reduction of the Alon–Erdős bounds for Erdős 360

The target is a conjunction of two independent asymptotic estimates sandwiching `f(n)` between
two explicit functions of `n`. Each inequality is its own step.
-/

-- Reduction Erdos360.erdos_360.variants.alon_erdos.R1
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos360_erdos_360_variants_alon_erdos_R1

/-- The lower bound: `n^(1/3) / (log n)^(4/3) ≪ f(n)`. -/
def H1 : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) / Real.log n ^ (4 / 3 : ℝ))
    (fun n : ℕ => (Erdos360.f n : ℝ))

/-- The upper bound: `f(n) ≪ n^(1/3) / (log n)^(1/3) * (log log n)^(1/3)`. -/
def H2 : Prop :=
  Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (Erdos360.f n : ℝ))
    (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) / Real.log n ^ (1 / 3 : ℝ) *
      Real.log (Real.log n) ^ (1 / 3 : ℝ))
end OMA.R_Erdos360_erdos_360_variants_alon_erdos_R1
end
-- STEP Erdos360.erdos_360.variants.alon_erdos.R1.H1
example : OMA.R_Erdos360_erdos_360_variants_alon_erdos_R1.H1 := by
  unfold OMA.R_Erdos360_erdos_360_variants_alon_erdos_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos360.erdos_360.variants.alon_erdos.R1.H1
-- STEP Erdos360.erdos_360.variants.alon_erdos.R1.H2
example : OMA.R_Erdos360_erdos_360_variants_alon_erdos_R1.H2 := by
  unfold OMA.R_Erdos360_erdos_360_variants_alon_erdos_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos360.erdos_360.variants.alon_erdos.R1.H2
-- END Erdos360.erdos_360.variants.alon_erdos.R1

-- BEGIN Erdos364.erdos_364.R1
section

-- Reduction Erdos364.erdos_364.R1 of Erdős problem 364 (no three consecutive powerful numbers)
-- Credit: @marcusbuffett

/-!
# Three consecutive powerful numbers: the congruence conditions, and the open rest

A powerful number is one in which every prime factor occurs at least squared. A number that is
`2 (mod 4)` or `3, 6 (mod 9)` is not powerful. Among three consecutive numbers this pins down the
first one modulo `36`, which is the classical remark that a triple `n, n + 1, n + 2` of powerful
numbers needs `n ≡ 7, 27` or `35 (mod 36)`.

* `H1`: no triple starts at an `n` that is not `3 (mod 4)` (one of the three is `2 (mod 4)`).
* `H2`: no triple starts at an `n` whose residue modulo `9` is not `0`, `7` or `8` (the multiple
  of `3` among the three is not a multiple of `9`).
* `H3`: no triple starts at `n ≡ 7, 27, 35 (mod 36)`. This is the open problem and stays open.
-/

namespace OMA.R_Erdos364_erdos_364_R1

/-- The start of a triple is `3 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 ≠ 3 → ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2))

/-- The start of a triple is `0`, `7` or `8 (mod 9)`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 9 ≠ 0 → n % 9 ≠ 7 → n % 9 ≠ 8 →
    ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2))

/-- The open part: the three remaining classes modulo `36`. -/
def H3 : Prop :=
  ∀ n : ℕ, (n % 36 = 7 ∨ n % 36 = 27 ∨ n % 36 = 35) →
    ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2))
end OMA.R_Erdos364_erdos_364_R1
end
-- STEP Erdos364.erdos_364.R1.H1
example : OMA.R_Erdos364_erdos_364_R1.H1 := by
  unfold OMA.R_Erdos364_erdos_364_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos364.erdos_364.R1.H1
-- STEP Erdos364.erdos_364.R1.H2
example : OMA.R_Erdos364_erdos_364_R1.H2 := by
  unfold OMA.R_Erdos364_erdos_364_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos364.erdos_364.R1.H2
-- END Erdos364.erdos_364.R1

-- BEGIN Erdos365.erdos_365.parts.ii.R1
section

-- Reduction Erdos365.erdos_365.parts.ii.R1 of Erdős Problem 365 (Part ii)
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Dyadic `Finset` Reduction of Erdős Problem 365 (Part ii)

Reduces Erdős Problem 365(ii) (`#{0 < n ≤ x | Powerful n ∧ Powerful (n + 1)} ≤ C * (log x)^k`)
into two exact, lossless components:
1. `H1`: **Monotone Dyadic-Scale, `Set.ncard`-to-`Finset.card` & Log-Bridge** — equates the set
   cardinality with `((Finset.Icc 1 x).filter ...).card`, bounds `x` by `2 ^ (Nat.log 2 x + 1)`,
   and lifts a pure-`ℕ` dyadic bound `count(2 ^ m) ≤ m ^ k` to `count(x) ≤ C * (Real.log x) ^ k`
   with `C = (2 / Real.log 2) ^ k`.
2. `H2`: **Pure-`ℕ` Dyadic Consecutive-Powerful Count Core** — eliminates `ℝ`, `C`, `Real.log`,
   `Set.ncard`, and `Filter.atTop`: there exist `k, M : ℕ` such that for every `m ≥ M`, the number
   of consecutive powerful pairs `(n, n + 1)` with `1 ≤ n ≤ 2 ^ m` is at most `m ^ k`.
-/

namespace OMA.R_Erdos365_erdos_365_parts_ii_R1

open Filter
open scoped Classical

/-- Monotone dyadic-scale, `Set.ncard`-to-`Finset.card`, and log bridge: a pure-`ℕ` polynomial-in-`m`
bound on consecutive powerful pairs up to `2 ^ m` implies `Erdos365.erdos_365.parts.ii`. -/
def H1 : Prop :=
  (∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ((Finset.Icc 1 (2 ^ m)).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1))).card ≤
      m ^ k) →
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ x : ℕ in Filter.atTop,
    ({n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}.ncard : ℝ) ≤
      C * (Real.log x) ^ k

/-- Pure-`ℕ` dyadic consecutive-powerful count core: there exist `k, M : ℕ` such that for all
`m ≥ M`, the number of `1 ≤ n ≤ 2 ^ m` with both `n` and `n + 1` powerful is at most `m ^ k`. -/
def H2 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ((Finset.Icc 1 (2 ^ m)).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1))).card ≤
      m ^ k
end OMA.R_Erdos365_erdos_365_parts_ii_R1
end
-- STEP Erdos365.erdos_365.parts.ii.R1.H1
example : OMA.R_Erdos365_erdos_365_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos365_erdos_365_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos365.erdos_365.parts.ii.R1.H1
-- END Erdos365.erdos_365.parts.ii.R1

-- BEGIN Erdos366.erdos_366.variants.weaker.R2
section

/-! The two endpoints can be expressed as products of a cube, a fourth power,
and a fifth power. A finite arithmetic certificate excludes all first endpoints
up to 100000. The residual witness is a polynomial equation in positive integers. -/

open Finset

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R2

def H1 : Prop :=
  ∃ a b c d e f : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    100000 < a^3*b^4*c^5 ∧ a^3*b^4*c^5 + 1 = d^3*e^4*f^5

def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.Full 3 (a^3*b^4*c^5)

section Proof

/-- Separate prime exponents by their residues modulo three. -/
private theorem cube_full_factors {n : ℕ} (hn : 0 < n) (hf : Nat.Full 3 n) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n = a^3*b^4*c^5 := by
  let e := n.factorization
  let A (p : ℕ) := p ^ (e p / 3 - if e p % 3 = 0 then 0 else 1)
  let B (p : ℕ) := if e p % 3 = 1 then p else 1
  let C (p : ℕ) := if e p % 3 = 2 then p else 1
  let P := n.primeFactors
  have hp (p : ℕ) (h : p ∈ P) := (Nat.mem_primeFactors.mp h).1
  have hpos (p : ℕ) (h : p ∈ P) := (hp p h).pos
  have hA : 0 < ∏ p ∈ P, A p := Finset.prod_pos (fun p h => pow_pos (hpos p h) _)
  have hB : 0 < ∏ p ∈ P, B p := Finset.prod_pos (fun p h => by dsimp [B]; split; exact hpos p h; decide)
  have hC : 0 < ∏ p ∈ P, C p := Finset.prod_pos (fun p h => by dsimp [C]; split; exact hpos p h; decide)
  refine ⟨∏ p ∈ P,A p,∏ p ∈ P,B p,∏ p ∈ P,C p,hA,hB,hC,?_⟩
  rw [← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  change (∏ p ∈ P,p ^ e p) = _
  apply prod_congr rfl
  intro p hpP
  have he : 3 ≤ e p := ((hp p hpP).pow_dvd_iff_le_factorization hn.ne').mp (hf p hpP)
  have hnorm (j : ℕ) (hj : j < 3) (h : e p % 3 = j) :
      e p = (e p/3 - if j=0 then 0 else 1)*3 +
        (if j=1 then 4 else 0) + (if j=2 then 5 else 0) := by
    interval_cases j <;> simp_all <;> omega
  have hmod : e p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  by_cases hz : e p % 3 = 0
  · have h : (e p/3)*3 = e p := by omega
    simp [A,B,C,hz,← pow_mul,h]
  by_cases ho : e p % 3 = 1
  · simp [A,B,C,hz,ho,show e p % 3 ≠ 2 by omega,← pow_mul,← pow_add]
    congr 1
    have h := hnorm _ (by norm_num) ho
    simp at h
    omega
  have ht : e p % 3 = 2 := by omega
  simp [A,B,C,hz,ho,ht,← pow_mul,← pow_add]
  congr 1
  have h := hnorm _ (by norm_num) ht
  simp at h
  omega

private def power_table : List ℕ :=
  (List.range 10).flatMap fun c =>
    (List.range 17).flatMap fun b =>
      (List.range 46).filterMap fun a =>
        let v := (a+1)^3*(b+1)^4*(c+1)^5
        if v ≤ 100001 then some v else none

private theorem table_contains {n : ℕ} (hn : 0 < n) (hb : n ≤ 100001) (h : Nat.Full 3 n) :
    n ∈ power_table := by
  obtain ⟨a,b,c,ha,hb',hc,he⟩ := cube_full_factors hn h
  have h1 : a^3 ≤ n := by
    rw [he]
    have hC : 0 < c^5 := pow_pos hc _
    have hB : 0 < b^4 := pow_pos hb' _
    exact (Nat.le_mul_of_pos_right _ hB).trans (Nat.le_mul_of_pos_right _ hC)
  have h2 : b^4 ≤ n := by
    rw [he,mul_comm (a^3)]
    exact (Nat.le_mul_of_pos_right _ (pow_pos ha _)).trans (Nat.le_mul_of_pos_right _ (pow_pos hc _))
  have h3 : c^5 ≤ n := by
    rw [he,mul_comm]
    exact Nat.le_mul_of_pos_right _ (mul_pos (pow_pos ha _) (pow_pos hb' _))
  have haR : a ≤ 46 := by
    by_contra! h
    have hh : 47^3 ≤ a^3 := Nat.pow_le_pow_left h 3
    omega
  have hbR : b ≤ 17 := by
    by_contra! h
    have hh : 18^4 ≤ b^4 := Nat.pow_le_pow_left h 4
    omega
  have hcR : c ≤ 10 := by
    by_contra! h
    have hh : 11^5 ≤ c^5 := Nat.pow_le_pow_left h 5
    omega
  unfold power_table
  apply List.mem_flatMap.mpr
  refine ⟨c-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
  simp only [Nat.sub_add_cancel (show 1 ≤ a by omega),Nat.sub_add_cancel (show 1 ≤ b by omega),
    Nat.sub_add_cancel (show 1 ≤ c by omega),← he,if_pos hb]

private def explicit_table : List ℕ :=
  [1, 8, 27, 64, 125, 216, 343, 512, 729, 1000, 1331, 1728,
   2197, 2744, 3375, 4096, 4913, 5832, 6859, 8000, 9261, 10648, 12167, 13824,
   15625, 17576, 19683, 21952, 24389, 27000, 29791, 32768, 35937, 39304, 42875, 46656,
   50653, 54872, 59319, 64000, 68921, 74088, 79507, 85184, 91125, 97336, 16, 128,
   432, 1024, 2000, 3456, 5488, 8192, 11664, 16000, 21296, 27648, 35152, 43904,
   54000, 65536, 78608, 93312, 81, 648, 2187, 5184, 10125, 17496, 27783, 41472,
   59049, 81000, 256, 2048, 6912, 16384, 32000, 55296, 87808, 625, 5000, 16875,
   40000, 78125, 1296, 10368, 34992, 82944, 2401, 19208, 64827, 4096, 32768, 6561,
   52488, 10000, 80000, 14641, 20736, 28561, 38416, 50625, 65536, 83521, 32, 256,
   864, 2048, 4000, 6912, 10976, 16384, 23328, 32000, 42592, 55296, 70304, 87808,
   512, 4096, 13824, 32768, 64000, 2592, 20736, 69984, 8192, 65536, 20000, 41472,
   76832, 243, 1944, 6561, 15552, 30375, 52488, 83349, 3888, 31104, 19683, 62208,
   1024, 8192, 27648, 65536, 16384, 82944, 3125, 25000, 84375, 50000, 7776, 62208,
   16807, 32768, 59049, 100000]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem table_eq : power_table = explicit_table := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem no_adjacent_in_table : ∀ n ∈ explicit_table, n+1 ∉ explicit_table := by
  decide +kernel

private theorem no_small_pair :
    ¬ ∃ n : ℕ, 0 < n ∧ n ≤ 100000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,hB,h,h'⟩
  have ha := table_contains hn (by omega) h
  have hb := table_contains (by omega) (by omega) h'
  rw [table_eq] at ha hb
  exact no_adjacent_in_table n ha hb


/-- Every potential pair gives a witness for the residual arithmetic equation. -/
theorem specialized_witness :
    (∃ n : ℕ, 0 < n ∧ Nat.Full 3 n ∧ Nat.Full 3 (n+1)) → H1 := by
  rintro ⟨n,hn,h,h'⟩
  have hN : 100000 < n := by
    by_contra! hle
    exact no_small_pair ⟨n,hn,hle,h,h'⟩
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := cube_full_factors hn h
  obtain ⟨d,e,f,hd,he',hf,heq⟩ := cube_full_factors (by omega) h'
  exact ⟨a,b,c,d,e,f,ha,hb,hc,hd,he',hf,he ▸ hN,he ▸ heq⟩
end Proof
end OMA.R_Erdos366_erdos_366_variants_weaker_R2
end
-- STEP Erdos366.erdos_366.variants.weaker.R2.H2
example : OMA.R_Erdos366_erdos_366_variants_weaker_R2.H2 := by
  unfold OMA.R_Erdos366_erdos_366_variants_weaker_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos366.erdos_366.variants.weaker.R2.H2
-- END Erdos366.erdos_366.variants.weaker.R2

-- BEGIN Erdos366.erdos_366.variants.weaker.R3
section

/-! Mordell curves for the cubefull-pair question.
The coordinates X = D*z and Y = D*w satisfy Y² = X³ + D².
An odd prime in the coefficient must divide z. At the prime 2 the division by four
in (w² - 1)/4 is accounted for by requiring 32 to divide D*z³.
Source: @seanm27lol and collaborators, left-to-solve-research PR #7,
notes/erdos-366-cubefull.md. -/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R3

/-- Find a positive integral point on a normalized Mordell curve whose coefficient
and coordinates meet the stated local divisibility conditions. -/
def H1 : Prop :=
  ∃ D z w : ℕ, 0 < D ∧ 0 < z ∧ 1 < w ∧ Odd w ∧
    w ^ 2 = D * z ^ 3 + 1 ∧ 32 ∣ D * z ^ 3 ∧
    (∀ p ∈ D.primeFactors, ¬ p^3 ∣ D) ∧
    ∀ p ∈ D.primeFactors, p ≠ 2 → p ∣ z

/-- Recover cubefullness after dividing the Mordell parameter by four. -/
def H2 : Prop :=
  ∀ D z m : ℕ, 0 < D → 0 < m → 4 * m = D * z ^ 3 →
    32 ∣ D * z ^ 3 → (∀ p ∈ D.primeFactors, p ≠ 2 → p ∣ z) → Nat.Full 3 m

section Details

private theorem full_of_coprime_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hf : Nat.Full 3 (a*b)) : Nat.Full 3 a := by
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hc : p.Coprime b := Nat.Coprime.coprime_dvd_left hd hab
  have hprod := hf p (hprime.mem_primeFactors (dvd_mul_of_dvd_left hd b) (mul_pos ha hb).ne')
  exact (hc.pow_left 3).dvd_of_dvd_mul_right hprod

/-- Moving a prime cube from the coefficient into z preserves the point and local tests. -/
private theorem normalize_coefficient (D z : ℕ) (hD : 0 < D) (hz : 0 < z)
    (hlocal : ∀ p ∈ D.primeFactors, p ≠ 2 → p ∣ z) :
    ∃ d t : ℕ, 0 < d ∧ 0 < t ∧ d*t^3 = D*z^3 ∧
      (∀ p ∈ d.primeFactors, ¬ p^3 ∣ d) ∧
      (∀ p ∈ d.primeFactors, p ≠ 2 → p ∣ t) := by
  induction D using Nat.strong_induction_on generalizing z with
  | h D ih =>
    by_cases hfree : ∀ p ∈ D.primeFactors, ¬ p^3 ∣ D
    · exact ⟨D, z, hD, hz, rfl, hfree, hlocal⟩
    · push Not at hfree
      obtain ⟨p, hp, k, hk⟩ := hfree
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hkpos : 0 < k := by
        by_contra! h
        simp [show k = 0 by omega] at hk
        omega
      have hcube : 1 < p^3 := one_lt_pow₀ hprime.one_lt (by decide)
      have hsmall : k < D := hk ▸ lt_mul_of_one_lt_left hkpos hcube
      have hkdiv : k ∣ D := ⟨p^3, by rw [hk]; ac_rfl⟩
      have hnext : ∀ l ∈ k.primeFactors, l ≠ 2 → l ∣ p*z := by
        intro l hl hne
        have hlD := Nat.primeFactors_mono hkdiv hD.ne' hl
        exact dvd_mul_of_dvd_right (hlocal l hlD hne) p
      obtain ⟨d, t, hd, ht, he, hf, hl⟩ :=
        ih k hsmall (p*z) hkpos (mul_pos hprime.pos hz) hnext
      refine ⟨d, t, hd, ht, ?_, hf, hl⟩
      rw [he, hk]
      ring

/-- Each possible pair yields an integral point with the required local data. -/
theorem point_of_pair {n : ℕ} (hn : 0 < n)
    (hf : Nat.Full 3 n) (hg : Nat.Full 3 (n+1)) : H1 := by
  let m := n*(n+1)
  have hm : 0 < m := mul_pos hn (Nat.succ_pos _)
  have hfull : Nat.Full 3 m := by
    intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hprime.dvd_mul.mp hd with h | h
    · exact dvd_mul_of_dvd_left (hf p (hprime.mem_primeFactors h hn.ne')) _
    · exact dvd_mul_of_dvd_right (hg p (hprime.mem_primeFactors h (Nat.succ_ne_zero _))) _
  let z := ∏ p ∈ m.primeFactors, p
  have hz : 0 < z := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hz3 : z^3 ∣ m := by
    calc z^3 = ∏ p ∈ m.primeFactors, p^3 := (Finset.prod_pow ..).symm
      _ ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        exact pow_dvd_pow _ (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hm.ne').mp (hfull p hp))
      _ = m := (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  obtain ⟨q, hq⟩ := hz3
  have hqpos : 0 < q := by by_contra! h; simp [show q=0 by omega] at hq; omega
  have h8 : 8 ∣ m := by
    have h2 : 2 ∣ m := by
      by_cases he : 2 ∣ n
      · exact dvd_mul_of_dvd_left he _
      · exact dvd_mul_of_dvd_right (show 2 ∣ n+1 by omega) _
    exact hfull 2 (Nat.prime_two.mem_primeFactors h2 hm.ne')
  have hx : (4*q)*z^3 = 4*m := by rw [hq]; ring
  have hodd : ∀ p ∈ (4*q).primeFactors, p ≠ 2 → p ∣ z := by
    intro p hp hne
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hq' : p ∣ q := by
      rcases hprime.dvd_mul.mp hd with h4 | hq'
      · have h2 : p ∣ 2 := hprime.dvd_of_dvd_pow (show p ∣ 2^2 from h4)
        exact (hne ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h2)).elim
      · exact hq'
    have hpm : p ∣ m := hq ▸ dvd_mul_of_dvd_right hq' _
    exact Finset.dvd_prod_of_mem _ (hprime.mem_primeFactors hpm hm.ne')
  obtain ⟨D, t, hD, ht, hparam, hfree, hlocal⟩ :=
    normalize_coefficient (4*q) z (by positivity) hz hodd
  refine ⟨D, t, 2*n+1, hD, ht, by omega, ⟨n,rfl⟩, ?_, ?_, hfree, hlocal⟩
  · rw [hparam, hx]
    dsimp [m]
    ring
  · rw [hparam, hx]
    omega
end Details
end OMA.R_Erdos366_erdos_366_variants_weaker_R3
end
-- STEP Erdos366.erdos_366.variants.weaker.R3.H2
example : OMA.R_Erdos366_erdos_366_variants_weaker_R3.H2 := by
  unfold OMA.R_Erdos366_erdos_366_variants_weaker_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos366.erdos_366.variants.weaker.R3.H2
-- END Erdos366.erdos_366.variants.weaker.R3

-- BEGIN Erdos366.erdos_366.variants.weaker.R4
section

-- Reduction Erdos366.erdos_366.variants.weaker.R4 of Erdős Problem 366 — weaker
-- Credit: @Saschadss

/-!
# Real Quadratic Pell Equation and Square-Cube Reduction for Erdős Problem 366 (weaker)

Unlike `R2` (modulo-3 exponent split `a^3 b^4 c^5`) and `R3` (genus-1 Mordell curve
`w^2 = D z^3 + 1`), this reduction extracts the parity of prime exponents (`m = A^3 Y^2` with
`A` squarefree) to map consecutive `3`-full pairs bijectively onto solutions of the classical
real quadratic Pell equation `W^2 - (A * B) * V^2 = 1` with `V = 2 * A * B * X * Y` over the
non-square discriminant `D = A * B > 1`:

* `H1` (Square-cube `2`-fullness criterion for `3`-fullness, standalone provable theorem):
  for any positive `A, Y`, if `A^2 * Y` is `2`-full then `A^3 * Y^2` is `3`-full.
* `H2` (Coprime-squarefree Pell system for consecutive `3`-full integers):
  existence of coprime squarefree `A, B` with `1 < A * B` and positive `X, Y, W` satisfying
  `W^2 = (A * B) * (2 * A * B * X * Y)^2 + 1`, `W = 2 * A^3 * Y^2 + 1`, and `2`-fullness of
  `A^2 * Y` and `B^2 * X`.

We also prove the exact converse `pell_of_weaker` inside this file, certifying that `H2` is
100% lossless (`Erdos366.erdos_366.variants.weaker ↔ H2`).
-/

open Finset

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R4

/-- Square-cube reduction from `2`-fullness to `3`-fullness: whenever `A, Y > 0` and `A^2 * Y`
is `2`-full, `A^3 * Y^2` is `3`-full. -/
def H1 : Prop :=
  ∀ A Y : ℕ, 0 < A → 0 < Y → Nat.Full 2 (A ^ 2 * Y) → Nat.Full 3 (A ^ 3 * Y ^ 2)

/-- Real quadratic Pell characterization of consecutive `3`-full integers:
there exist coprime squarefree `A, B` with `1 < A * B` and positive `X, Y, W` solving the Pell
equation `W^2 = (A * B) * (2 * A * B * X * Y)^2 + 1` with `W = 2 * A^3 * Y^2 + 1` such that
both `A^2 * Y` and `B^2 * X` are `2`-full. -/
def H2 : Prop :=
  ∃ A B X Y W : ℕ,
    0 < A ∧ 0 < B ∧ 0 < X ∧ 0 < Y ∧
    Squarefree A ∧ Squarefree B ∧ Nat.Coprime A B ∧ 1 < A * B ∧
    W ^ 2 = (A * B) * (2 * A * B * X * Y) ^ 2 + 1 ∧
    W = 2 * A ^ 3 * Y ^ 2 + 1 ∧
    Nat.Full 2 (A ^ 2 * Y) ∧ Nat.Full 2 (B ^ 2 * X)

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    refine ⟨?_, haP.squarefree, ih hsP⟩
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact (Nat.coprime_primes haP (hsP p hp)).mpr (fun heq => ha (heq ▸ hp))

/-- Every positive `3`-full integer decomposes canonically as `A^3 * Y^2` with `A` squarefree
and `A^2 * Y` being `2`-full. -/
theorem square_cube_decomp {m : ℕ} (hm : 0 < m) (hfull : Nat.Full 3 m) :
    ∃ A Y : ℕ, 0 < A ∧ 0 < Y ∧ Squarefree A ∧ m = A ^ 3 * Y ^ 2 ∧ Nat.Full 2 (A ^ 2 * Y) := by
  let P := m.primeFactors
  let e := m.factorization
  let S := P.filter (fun p => e p % 2 = 1)
  let fY : ℕ → ℕ := fun p => p ^ ((e p - if e p % 2 = 1 then 3 else 0) / 2)
  let A := ∏ p ∈ S, p
  let Y := ∏ p ∈ P, fY p
  have hpP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hApos : 0 < A := Finset.prod_pos fun p hp => (hpP p (Finset.mem_filter.mp hp).1).pos
  have hYpos : 0 < Y := Finset.prod_pos fun p hp => pow_pos (hpP p hp).pos _
  have hAsf : Squarefree A := squarefree_prod_primes S fun p hp => hpP p (Finset.mem_filter.mp hp).1
  have hEq : m = A ^ 3 * Y ^ 2 := by
    have hA_ite : A = ∏ p ∈ P, (if e p % 2 = 1 then p else 1) := by
      dsimp [A, S]
      rw [Finset.prod_filter]
    rw [hA_ite]
    dsimp [Y]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    change (∏ p ∈ P, p ^ e p) = _
    refine Finset.prod_congr rfl fun p hp => ?_
    have he3 : 3 ≤ e p := ((hpP p hp).pow_dvd_iff_le_factorization hm.ne').mp (hfull p hp)
    dsimp [fY]
    by_cases hodd : e p % 2 = 1
    · simp only [hodd, ↓reduceIte, ← pow_mul, ← pow_add]
      congr 1
      omega
    · simp only [hodd, ↓reduceIte, one_pow, one_mul, ← pow_mul]
      congr 1
      omega
  refine ⟨A, Y, hApos, hYpos, hAsf, hEq, ?_⟩
  intro q hq
  obtain ⟨hqPrime, hqDvd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqm : q ∣ m := by
    rw [hEq]
    exact dvd_trans hqDvd ⟨A * Y, by ring⟩
  have hqP : q ∈ P := hqPrime.mem_primeFactors hqm hm.ne'
  have he3 : 3 ≤ e q := (hqPrime.pow_dvd_iff_le_factorization hm.ne').mp (hfull q hqP)
  by_cases hodd : e q % 2 = 1
  · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqP, hodd⟩
    have hqA : q ∣ A := Finset.dvd_prod_of_mem _ hqS
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hqA 2) Y
  · have hexp : 2 ≤ (e q - if e q % 2 = 1 then 3 else 0) / 2 := by
      simp only [hodd, ↓reduceIte, Nat.sub_zero]
      omega
    have hq2fY : q ^ 2 ∣ fY q := pow_dvd_pow q hexp
    have hfYY : fY q ∣ Y := Finset.dvd_prod_of_mem _ hqP
    exact dvd_mul_of_dvd_right (dvd_trans hq2fY hfYY) (A ^ 2)

/-- Converse certifying losslessness: every pair of consecutive `3`-full positive integers yields
a witness to `H2`. -/
theorem pell_of_weaker (h : type_of% @Erdos366.erdos_366.variants.weaker) : H2 := by
  obtain ⟨n, hn, hfn, hfn1⟩ := h
  obtain ⟨A, Y, hA, hY, hsfA, hEqA, hf2A⟩ := square_cube_decomp hn hfn
  obtain ⟨B, X, hB, hX, hsfB, hEqB, hf2B⟩ := square_cube_decomp (show 0 < n + 1 by omega) hfn1
  have hAdvd : A ∣ n := by
    rw [hEqA]
    exact ⟨A ^ 2 * Y ^ 2, by ring⟩
  have hBdvd : B ∣ n + 1 := by
    rw [hEqB]
    exact ⟨B ^ 2 * X ^ 2, by ring⟩
  have hcop_n : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hcop : Nat.Coprime A B :=
    Nat.Coprime.coprime_dvd_left hAdvd (Nat.Coprime.coprime_dvd_right hBdvd hcop_n)
  have hgap : B ^ 3 * X ^ 2 = A ^ 3 * Y ^ 2 + 1 := by omega
  have hab1 : 1 < A * B := by
    have hab0 : 0 < A * B := mul_pos hA hB
    by_contra hle
    have hab_eq : A * B = 1 := by omega
    have hA1 : A = 1 := by nlinarith
    have hB1 : B = 1 := by nlinarith
    rw [hA1, hB1] at hgap
    simp only [one_pow, one_mul] at hgap
    have hYX : Y < X := by nlinarith
    have hYX1 : Y + 1 ≤ X := by omega
    have hsq : (Y + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hYX1 2
    nlinarith
  refine ⟨A, B, X, Y, 2 * A ^ 3 * Y ^ 2 + 1, hA, hB, hX, hY, hsfA, hsfB, hcop, hab1, ?_, rfl,
    hf2A, hf2B⟩
  calc
    (2 * A ^ 3 * Y ^ 2 + 1) ^ 2
        = 4 * (A ^ 3 * Y ^ 2) * (A ^ 3 * Y ^ 2 + 1) + 1 := by ring
    _ = 4 * (A ^ 3 * Y ^ 2) * (B ^ 3 * X ^ 2) + 1 := by rw [← hgap]
    _ = (A * B) * (2 * A * B * X * Y) ^ 2 + 1 := by ring
end OMA.R_Erdos366_erdos_366_variants_weaker_R4
end
-- STEP Erdos366.erdos_366.variants.weaker.R4.H1
example : OMA.R_Erdos366_erdos_366_variants_weaker_R4.H1 := by
  unfold OMA.R_Erdos366_erdos_366_variants_weaker_R4.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos366.erdos_366.variants.weaker.R4.H1
-- END Erdos366.erdos_366.variants.weaker.R4

-- BEGIN Erdos367.erdos_367.parts.i.R1
section

/-!
# Erdős Problem 367 (i): split off windows of length at most 2

For k ≤ 2 the bound is trivial, as van Doorn notes: the 2-full part B₂(m) divides m, so the
product over a window of length k ≤ 2 starting at n is at most (n + 2)² ≤ 4n², which is
n^(2 + o(1)). H1 records these lengths; H2 is the open part, k ≥ 3, where the stronger bound
≪ n² is known to fail (`Erdos367.erdos_367.variants.k_ge_three_lower`).
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos367_erdos_367_parts_i_R1

open Asymptotics Filter Erdos367

/-- The n^(2+o(1)) bound for windows of length 1 and 2. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)

/-- The n^(2+o(1)) bound for every window length k ≥ 3. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)
end OMA.R_Erdos367_erdos_367_parts_i_R1
end
-- STEP Erdos367.erdos_367.parts.i.R1.H1
example : OMA.R_Erdos367_erdos_367_parts_i_R1.H1 := by
  unfold OMA.R_Erdos367_erdos_367_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos367.erdos_367.parts.i.R1.H1
-- END Erdos367.erdos_367.parts.i.R1

-- BEGIN Erdos368.erdos_368.lower_bound.R1
section

/-!
# Frontier-reducer split of Erdos368.erdos_368.lower_bound (template b)

H1 is the eventual bound F(n) ≥ c (log n)^2 with its own constant; H2 is positivity of F on n ≥ 1. The finite initial range is absorbed by shrinking c. H2 is easy; nearly all difficulty stays in H1.
-/
namespace OMA.R_Erdos368_erdos_368_lower_bound_R1

open Filter Erdos368

lemma fin_pos (P : ℕ → Prop) (g : ℕ → ℝ) (h : ∀ n, P n → 0 < g n) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, n < N → P n → δ ≤ g n := by
  induction N with
  | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨δ, hδ, hb⟩ := ih
    by_cases hP : P N
    · refine ⟨min δ (g N), lt_min hδ (h N hP), fun n hn hPn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h' | h'
      · exact (min_le_left _ _).trans (hb n h' hPn)
      · subst h'; exact min_le_right _ _
    · refine ⟨δ, hδ, fun n hn hPn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h' | h'
      · exact hb n h' hPn
      · subst h'; exact absurd hPn hP

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ n → c * Real.log n ^ 2 ≤ (F n : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < (F n : ℝ)
end OMA.R_Erdos368_erdos_368_lower_bound_R1
end
-- STEP Erdos368.erdos_368.lower_bound.R1.H2
example : OMA.R_Erdos368_erdos_368_lower_bound_R1.H2 := by
  unfold OMA.R_Erdos368_erdos_368_lower_bound_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos368.erdos_368.lower_bound.R1.H2
-- END Erdos368.erdos_368.lower_bound.R1

-- BEGIN Erdos372.erdos_372.R1
section

/-! Sungjin Kim, *Two remarks on the largest prime factors of n and n+1*,
Lemmas 2.1, 3.1 and §4.1. A pair of primes in a system of linear forms
produces the first two largest factors. The common multiplier also forces
the third integer to factor into two strictly smaller pieces. -/
namespace OMA.R_Erdos372_erdos_372_R1
open Finset

/-- The two-prime case of Maynard–Tao–Polymath8b for the admissible linear
forms a*r+1. Admissibility at every prime follows by taking r=0. -/
def H1 : Prop := ∀ A : Finset ℕ, A.card = 50 → (∀ a ∈ A, 0 < a) →
    ∀ X : ℕ, ∃ r > X, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ (a*r+1).Prime ∧ (b*r+1).Prime

/-- Heath-Brown's divisibility sets (Kim, Lemma 3.1). -/
def H2 : Prop := ∀ k : ℕ, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧
    ∀ a ∈ A, ∀ b ∈ A, a < b → b-a ∣ a

lemma largest (v p : ℕ) (v0 : 0 < v) (vp : v ≤ p) (hp : p.Prime) :
    (v*p).maxPrimeFac = p := by
  rw [Nat.maxPrimeFac_mul v0.ne' hp.ne_zero,hp.maxPrimeFac_eq_self,max_eq_right]
  exact Nat.maxPrimeFac_le.trans vp

lemma triple (a b s u c : ℕ) (ha : 0 < a) (hu : 0 < u) (hc : 0 < c)
    (hs : s=(u+2)*c) (hab : a<b) (he : u*b=(u+1)*a)
    (hsize : u+2 < a*s+1) (hp : (a*s+1).Prime) (hq : (b*s+1).Prime) :
    let n := u*(b*s+1)
    n.maxPrimeFac > (n+1).maxPrimeFac ∧ (n+1).maxPrimeFac > (n+2).maxPrimeFac := by
  dsimp only
  have ord : a*s+1 < b*s+1 := by
    apply Nat.add_lt_add_right
    exact Nat.mul_lt_mul_of_pos_right hab (by rw [hs]; positivity)
  have next : u*(b*s+1)+1=(u+1)*(a*s+1) := by nlinarith only [congrArg (·*s) he]
  let w := 1+(u+1)*a*c
  have next2 : u*(b*s+1)+2=(u+2)*w := by
    rw [show u*(b*s+1)+2=(u*(b*s+1)+1)+1 by omega,next,hs]
    dsimp [w]; ring
  have wpos : 0<w := by dsimp [w]; omega
  have wlt : w<a*s+1 := by
    rw [hs]; dsimp [w]; nlinarith only [Nat.mul_pos ha hc]
  rw [next,next2,largest _ _ hu (by omega) hq,largest _ _ (by omega) (by omega) hp,
    Nat.maxPrimeFac_mul (by omega) wpos.ne']
  exact ⟨ord,max_lt (Nat.maxPrimeFac_le.trans_lt hsize) (Nat.maxPrimeFac_le.trans_lt wlt)⟩
end OMA.R_Erdos372_erdos_372_R1
end
-- STEP Erdos372.erdos_372.R1.H2
example : OMA.R_Erdos372_erdos_372_R1.H2 := by
  unfold OMA.R_Erdos372_erdos_372_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos372.erdos_372.R1.H2
-- END Erdos372.erdos_372.R1
