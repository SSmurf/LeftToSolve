import Mathlib
import FormalConjectures.ErdosProblems.«733»
import FormalConjectures.ErdosProblems.«734»
import FormalConjectures.ErdosProblems.«743»
import FormalConjectures.ErdosProblems.«748»
import FormalConjectures.ErdosProblems.«749»
import FormalConjectures.ErdosProblems.«751»
import FormalConjectures.ErdosProblems.«757»
import FormalConjectures.ErdosProblems.«75»
import FormalConjectures.ErdosProblems.«768»
import FormalConjectures.ErdosProblems.«773»
import Mathlib.Tactic
set_option maxHeartbeats 40000

-- BEGIN Erdos733.erdos_733.variants.limit_exists.R1
section

/-!
Between consecutive square indices, monotonicity traps the line-profile
count. The two square-root normalizations have ratio tending to one.
-/

open Erdos733 Filter Topology

namespace OMA.R_Erdos733_erdos_733_variants_limit_exists_R1

def H1 : Prop :=
  Monotone (fun n => (allLinesSequences n).ncard) ∧
    ∀ n, 0 < (allLinesSequences n).ncard

def H2 : Prop :=
  ∃ c : ℝ, Tendsto
    (fun k : ℕ => Real.log ((allLinesSequences (k * k)).ncard : ℝ) / (k : ℝ))
    atTop (𝓝 c)

section Proof

private theorem sqrt_atTop_nat : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (m * m)] with n hn
  exact Nat.le_sqrt.mpr hn

private theorem sqrt_bounds (n : ℕ) :
    (n.sqrt : ℝ) ≤ Real.sqrt n ∧ Real.sqrt n ≤ (n.sqrt : ℝ) + 1 := by
  refine ⟨Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n), ?_⟩
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  exact_mod_cast (Nat.lt_succ_sqrt' n).le

private theorem sqrt_ratio_lower :
    Tendsto (fun n : ℕ => (n.sqrt : ℝ) / Real.sqrt n) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hL : Tendsto (fun n : ℕ => 1 - (Real.sqrt n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
    linarith [(sqrt_bounds n).2]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    exact (div_le_one hp).mpr (sqrt_bounds n).1

private theorem sqrt_ratio_upper :
    Tendsto (fun n : ℕ => ((n.sqrt : ℝ) + 1) / Real.sqrt n) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [add_div, one_div, add_zero] using sqrt_ratio_lower.add hi
end Proof
end OMA.R_Erdos733_erdos_733_variants_limit_exists_R1
end
-- STEP Erdos733.erdos_733.variants.limit_exists.R1.H1
example : OMA.R_Erdos733_erdos_733_variants_limit_exists_R1.H1 := by
  unfold OMA.R_Erdos733_erdos_733_variants_limit_exists_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos733.erdos_733.variants.limit_exists.R1.H1
-- END Erdos733.erdos_733.variants.limit_exists.R1

-- BEGIN Erdos734.erdos_734.R1
section

-- Reduction Erdos734.erdos_734.R1 of Erdős Problem 734
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Quadratic & Bounded-Block-Size Reduction of Erdős Problem 734

Reduces Erdős Problem 734 (existence of non-trivial pairwise balanced designs `H` on `Fin n` with
at most `C * √n` blocks of every size `t`) into two exact, lossless components:
1. `H1`: **Pure-`ℕ` Square-Root & Empty-Size (`t ≥ n`) Bridge** — handles all block sizes `t ≥ n`
   automatically (since `∀ e ∈ H, e.card < n` makes `{e ∈ H | e.card = t}` empty), and lifts the
   pure-`ℕ` quadratic bound `({e ∈ H | e.card = t}.card)^2 ≤ K * n` for `t < n` to
   `card ≤ √(max K 1) * √n`.
2. `H2`: **Pure-`ℕ` Pairwise-Balanced-Design Multiplicity Core** — eliminates `ℝ`, `C`,
   `Real.sqrt`, `Filter.atTop`, and redundant block sizes `t ≥ n`.
-/

namespace OMA.R_Erdos734_erdos_734_R1

open Filter Asymptotics
open scoped Classical

/-- Pure-`ℕ` square-root and empty-size bridge: pure-`ℕ` quadratic bounds `card^2 ≤ K * n` for
block sizes `t < n` imply `Erdos734.erdos_734`. -/
def H1 : Prop :=
  (∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ, t < n →
        ({e ∈ H | e.card = t}.card) ^ 2 ≤ K * n) →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n

/-- Pure-`ℕ` pairwise-balanced-design multiplicity core: there exist `K, N : ℕ` such that for all
`n ≥ N`, there is a non-trivial pairwise balanced design `H` on `Fin n` with
`({e ∈ H | e.card = t}.card) ^ 2 ≤ K * n` for every `t < n`. -/
def H2 : Prop :=
  ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ, t < n →
        ({e ∈ H | e.card = t}.card) ^ 2 ≤ K * n
end OMA.R_Erdos734_erdos_734_R1
end
-- STEP Erdos734.erdos_734.R1.H1
example : OMA.R_Erdos734_erdos_734_R1.H1 := by
  unfold OMA.R_Erdos734_erdos_734_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos734.erdos_734.R1.H1
-- END Erdos734.erdos_734.R1

-- BEGIN Erdos743.erdos_743.variants.almost_linear_degree.R1
section

-- Reduction Erdos743.erdos_743.variants.almost_linear_degree.R1 of Erdős Problem 743 — almost linear degree
-- Credit: @Bondyboy2001
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1

open Filter SimpleGraph
open scoped Classical

/-- The complete-host instance of the general tree-packing theorem of Allen, Böttcher,
Clemens, Hladký, Piguet, and Taraz, with a fixed margin around the medium-sized trees.
This permits arbitrary families of sizes, with only the total edge budget constrained. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
      (∀ k ∈ S, 1 ≤ k ∧ k ≤ n ∧ (T k).IsTree) →
      (∀ k ∈ S, ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
      (∑ k ∈ S, (T k).edgeFinset.card) ≤
        (⊤ : SimpleGraph (Fin n)).edgeFinset.card →
      5 * n ≤ 8 * (S.filter (fun k => n ≤ 8 * k ∧ 8 * k ≤ 7 * n)).card →
        Erdos743.IsPacking n (S : Set ℕ) T

/-- A full interval of tree sizes contains sufficiently many medium-sized trees. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  5 * n ≤ 8 * ((Finset.Icc 2 n).filter
    (fun k => n ≤ 8 * k ∧ 8 * k ≤ 7 * n)).card

theorem medium_trees_eventually : H2 := by
  apply Filter.eventually_atTop.2
  refine ⟨64, ?_⟩
  intro n hn
  have hs : Finset.Icc (n / 8 + 1) (7 * n / 8) ⊆
      (Finset.Icc 2 n).filter (fun k => n ≤ 8 * k ∧ 8 * k ≤ 7 * n) := by
    intro k hk
    simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
    constructor
    · constructor <;> omega
    · constructor <;> omega
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc] at hc
  omega
end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1
end
-- STEP Erdos743.erdos_743.variants.almost_linear_degree.R1.H2
example : OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1.H2 := by
  unfold OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos743.erdos_743.variants.almost_linear_degree.R1.H2
-- END Erdos743.erdos_743.variants.almost_linear_degree.R1

-- BEGIN Erdos743.erdos_743.variants.bounded_degree.R1
section

/-! The tree packing conjecture for trees of bounded degree (Joos, Kim, Kühn and Osthus)
from the theorem of Allen, Böttcher, Clemens, Hladký, Piguet and Taraz, The tree packing
conjecture for trees of almost linear maximum degree (arXiv 2106.11720): the trees pack for
large n whenever all maximum degrees are at most c n / log n. This is the catalogue's
Erdos743.erdos_743.variants.almost_linear_degree. A fixed degree bound d is eventually below
c n / log n, which is a statement about real functions only. -/

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1
open Filter Classical

/-- The theorem of Allen, Böttcher, Clemens, Hladký, Piguet and Taraz. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
  (∀ k ∈ Set.Icc 2 n,
    (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
    Erdos743.IsPacking n (Set.Icc 2 n) T

/-- Every constant is eventually at most c n / log n. -/
def H2 : Prop := ∀ c : ℝ, 0 < c → ∀ d : ℕ,
  ∀ᶠ n : ℕ in atTop, (d : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)
end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1
end
-- STEP Erdos743.erdos_743.variants.bounded_degree.R1.H2
example : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1.H2 := by
  unfold OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos743.erdos_743.variants.bounded_degree.R1.H2
-- END Erdos743.erdos_743.variants.bounded_degree.R1

-- BEGIN Erdos743.erdos_743.variants.bounded_degree.R1.H1.R1
section

/-! Allen, Böttcher, Clemens, Hladký, Piguet and Taraz, arXiv:2106.11720,
Section 2. For the trees of intermediate order, Theorem 5 handles a positive
density of trees with linearly many leaves. Otherwise the degree sum and a
greedy path argument supply linearly many disjoint bare paths in many trees,
which is the setting of Theorem 10. We use paths with twelve degree-two
vertices, hence eleven edges. -/

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1
open Filter Finset SimpleGraph
open scoped Classical

/-- Degree accounting for the vertices outside the paths of degree two. -/
def H1 : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), 2 ≤ k → G.IsTree →
    let L := (univ.filter (fun v => G.degree v = 1)).card
    let B := univ.filter (fun v => G.degree v ≠ 2)
    B.card ≤ 2*L ∧ (∑ v ∈ B, G.degree v) ≤ 4*L

/-- Extract disjoint bare paths when both the number and total degree of exceptions are small. -/
def H2 : Prop :=
  ∀ (k r : ℕ) (G : SimpleGraph (Fin k)), 0 < r → 4000000*r ≤ k → G.IsTree →
    let B := univ.filter (fun v => G.degree v ≠ 2)
    B.card ≤ 2*r → (∑ v ∈ B, G.degree v) ≤ 4*r →
    (∃ f : Fin r × Fin 12 → Fin k, Function.Injective f ∧
      (∀ i (j : Fin 11), G.Adj (f (i,j.castSucc)) (f (i,j.succ))) ∧
      ∀ i j, G.degree (f (i,j)) = 2)

/-- Leaf-rich packing, the complete-host tree case of Theorem 5. -/
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c*(n:ℝ)/Real.log n) →
    let r := n/100000000
    let S := Icc ((n+7)/8) (7*n/8)
    r ≤ (S.filter (fun k => r ≤ (univ.filter (fun v => (T k).degree v = 1)).card)).card →
      Erdos743.IsPacking n (Set.Icc 2 n) T

/-- Packing using bare paths and the remaining trees' odd-degree leaves, Theorem 10. -/
def H4 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c*(n:ℝ)/Real.log n) →
    let r := n/100000000
    let S := Icc ((n+7)/8) (7*n/8)
    r ≤ (S.filter (fun k => (∃ f : Fin r × Fin 12 → Fin k, Function.Injective f ∧
      (∀ i (j : Fin 11), (T k).Adj (f (i,j.castSucc)) (f (i,j.succ))) ∧
      ∀ i j, (T k).degree (f (i,j)) = 2))).card →
      Erdos743.IsPacking n (Set.Icc 2 n) T
end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1
end
-- STEP Erdos743.erdos_743.variants.bounded_degree.R1.H1.R1.H1
example : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos743.erdos_743.variants.bounded_degree.R1.H1.R1.H1
-- STEP Erdos743.erdos_743.variants.bounded_degree.R1.H1.R1.H2
example : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos743.erdos_743.variants.bounded_degree.R1.H1.R1.H2
-- END Erdos743.erdos_743.variants.bounded_degree.R1.H1.R1

-- BEGIN Erdos748.erdos_748.variants.asymptotic.R1
section

-- Reduction Erdos748.erdos_748.variants.asymptotic.R1 of Erdős Problem 748 — asymptotic
-- Credit: @Andyi955
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target says that the two parity subsequences of the normalised count of sum-free sets
-- converge, with positive limits. Each subsequence is an independent convergence claim, so the
-- existence of the two constants is split per parity.

namespace OMA.R_Erdos748_erdos_748_variants_asymptotic_R1

open Erdos748 Filter

/-- The even subsequence `m ↦ f (2 * m) / 2 ^ m` converges to a positive limit. -/
def H1 : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    Tendsto (fun m : ℕ => (f (2 * m) : ℝ) / 2 ^ m) atTop (nhds c₀)

/-- The odd subsequence `m ↦ f (2 * m + 1) / 2 ^ ((2 * m + 1) / 2)` converges to a positive
limit. -/
def H2 : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧
    Tendsto (fun m : ℕ => (f (2 * m + 1) : ℝ) / 2 ^ ((2 * m + 1 : ℝ) / 2)) atTop (nhds c₁)
end OMA.R_Erdos748_erdos_748_variants_asymptotic_R1
end
-- STEP Erdos748.erdos_748.variants.asymptotic.R1.H1
example : OMA.R_Erdos748_erdos_748_variants_asymptotic_R1.H1 := by
  unfold OMA.R_Erdos748_erdos_748_variants_asymptotic_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos748.erdos_748.variants.asymptotic.R1.H1
-- STEP Erdos748.erdos_748.variants.asymptotic.R1.H2
example : OMA.R_Erdos748_erdos_748_variants_asymptotic_R1.H2 := by
  unfold OMA.R_Erdos748_erdos_748_variants_asymptotic_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos748.erdos_748.variants.asymptotic.R1.H2
-- END Erdos748.erdos_748.variants.asymptotic.R1

-- BEGIN Erdos749.erdos_749.R1
section

-- Reduction Erdos749.erdos_749.R1 of Erdős Problem 749
-- Credit: @Oceanswave

/-!
# Uniform Finite-Window & Bounded-Representation Reduction of Erdős Problem 749

Reduces Erdős Problem 749 (existence of `A ⊆ ℕ` with `lowerDensity (A + A) ≥ 1 - ε` and
`sumRep A ≪ 1`) into two exact, lossless components:
1. `H1`: **Rational-Grid & Uniform Finite-Window Bridge** — translating discrete precision `1 / k`,
   uniform global representation caps `∀ n, sumRep A n ≤ C`, and eventual prefix counts
   `|(A + A) ∩ [0, N)| ≥ (1 - 1 / k) * N` into `lowerDensity (A + A) ≥ 1 - ε` and `sumRep A ≪ 1`.
2. `H2`: **Discrete Uniform Additive-Basis Core** — for every `k ≥ 1`, existence of `A`, `C`, `N0`
   with `∀ n, sumRep A n ≤ C` and `∀ N ≥ N0, (1 - 1 / k) * N ≤ |(A + A) ∩ [0, N)|`.
-/

namespace OMA.R_Erdos749_erdos_749_R1

open Filter Set Pointwise AdditiveCombinatorics Asymptotics
open scoped Classical

/-- Rational-grid and uniform finite-window bridge: uniform representation caps and eventual
prefix-count lower bounds at precision `1 / k` imply `Erdos749.erdos_749`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k →
    ∃ (A : Set ℕ) (C N0 : ℕ),
      (∀ n : ℕ, sumRep A n ≤ C) ∧
      (∀ N : ℕ, N0 ≤ N →
        (1 - 1 / (k : ℝ)) * (N : ℝ) ≤
          (((Finset.range N).filter (fun n => n ∈ A + A)).card : ℝ))) →
  ∀ ε > (0 : ℝ), ∃ A : Set ℕ, 1 - ε ≤ lowerDensity (A + A) ∧
    ((Nat.cast (R := ℝ) ∘ sumRep A) =O[atTop] (fun _ : ℕ => (1 : ℝ)))

/-- Discrete uniform additive-basis core: for every `k ≥ 1`, there exist `A ⊆ ℕ`, `C : ℕ`, and
`N0 : ℕ` such that every integer has at most `C` representations in `A + A` and every prefix
`[0, N)` for `N ≥ N0` contains at least `(1 - 1 / k) * N` elements of `A + A`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (A : Set ℕ) (C N0 : ℕ),
      (∀ n : ℕ, sumRep A n ≤ C) ∧
      (∀ N : ℕ, N0 ≤ N →
        (1 - 1 / (k : ℝ)) * (N : ℝ) ≤
          (((Finset.range N).filter (fun n => n ∈ A + A)).card : ℝ))
end OMA.R_Erdos749_erdos_749_R1
end
-- STEP Erdos749.erdos_749.R1.H1
example : OMA.R_Erdos749_erdos_749_R1.H1 := by
  unfold OMA.R_Erdos749_erdos_749_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos749.erdos_749.R1.H1
-- END Erdos749.erdos_749.R1

-- BEGIN Erdos75.erdos_75.R1
section

-- Reduction Erdos75.erdos_75.R1 of Erdős Problem 75
-- Credit: @Oceanswave

/-!
# Finite Vertex-Subset & Rational-Precision Reduction of Erdős Problem 75

Reduces Erdős Problem 75 (existence of a graph of order and chromatic number `ℵ_1` whose large
finite subgraphs all have independent sets of size `> n^(1 - ε)`) into two exact, lossless
components:
1. `H1`: **Subgraph-to-`Finset` & `1 / k` Precision Bridge** — converts arbitrary `G.Subgraph`
   instances of finite `ncard = n ≥ 1` into `S : Finset V` with `S.card = n`, and lifts discrete
   exponents `1 - 1 / k` (`k ≥ 1`) to every real `ε > 0`.
2. `H2`: **Discrete `Finset` Independent-Set Core** — existence of `G` with `chromaticCardinal = ℵ_1`
   and `#V = ℵ_1` such that for every `k ≥ 1`, eventually in `n`, every `n`-element `S : Finset V`
   contains an independent subset `I ⊆ S` with `I.card > n ^ (1 - 1 / k)`.
-/

namespace OMA.R_Erdos75_erdos_75_R1

open Cardinal Filter
open scoped Classical

/-- Subgraph-to-`Finset` and `1 / k` precision bridge: independent-set lower bounds `n ^ (1 - 1 / k)`
on all `n`-element `Finset V` subsets imply `Erdos75.erdos_75`. -/
def H1 : Prop :=
  (∃ (V : Type) (G : SimpleGraph V),
    G.chromaticCardinal = ℵ_ 1 ∧
    #V = ℵ_ 1 ∧
    ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ S : Finset V,
        S.card = n →
        ∃ I : Finset V,
          I ⊆ S ∧
          G.IsIndepSet (I : Set V) ∧
          (I.card : ℝ) > (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) →
  ∃ (V : Type) (G : SimpleGraph V),
    G.chromaticCardinal = ℵ_ 1 ∧
    #V = ℵ_ 1 ∧
    ∀ ε > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ H : G.Subgraph,
        H.verts.ncard = n →
        ∃ I : Finset V,
          (I : Set V) ⊆ H.verts ∧
          G.IsIndepSet (I : Set V) ∧
          (I.card : ℝ) > (n : ℝ) ^ (1 - ε)

/-- Discrete `Finset` independent-set core for Erdős Problem 75: existence of `G` of order and
chromatic number `ℵ_1` such that for every `k ≥ 1`, eventually every `n`-element vertex subset
`S : Finset V` contains an independent subset `I ⊆ S` of size `> n ^ (1 - 1 / k)`. -/
def H2 : Prop :=
  ∃ (V : Type) (G : SimpleGraph V),
    G.chromaticCardinal = ℵ_ 1 ∧
    #V = ℵ_ 1 ∧
    ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ S : Finset V,
        S.card = n →
        ∃ I : Finset V,
          I ⊆ S ∧
          G.IsIndepSet (I : Set V) ∧
          (I.card : ℝ) > (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))
end OMA.R_Erdos75_erdos_75_R1
end
-- STEP Erdos75.erdos_75.R1.H1
example : OMA.R_Erdos75_erdos_75_R1.H1 := by
  unfold OMA.R_Erdos75_erdos_75_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos75.erdos_75.R1.H1
-- END Erdos75.erdos_75.R1

-- BEGIN Erdos751.erdos_751.parts.i.R1
section

-- Reduction Erdos751.erdos_751.parts.i.R1 of Erdős Problem 751 — i
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open SimpleGraph

namespace OMA.R_Erdos751_erdos_751_parts_i_R1

/-- Finite critical subgraphs: every finite graph that is not 3-colourable contains a subgraph
that is 2-connected (more than two vertices, and deleting any one vertex leaves it connected)
with every vertex having at least three neighbours inside the subgraph. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), ¬ G.Colorable 3 →
    ∃ G' : G.Subgraph, 2 < Nat.card G'.verts ∧
      (∀ x : G'.verts, (G'.coe.induce {x}ᶜ).Connected) ∧
      (∀ x : G'.verts, 3 ≤ Nat.card (G'.coe.neighborSet x))

/-- Bondy and Vince: a finite 2-connected graph with minimum degree at least 3 has two cycle
lengths `m < m'` with `m' ≤ m + 2`. -/
def H2 : Prop :=
  ∀ (W : Type) [Finite W] (H : SimpleGraph W), 2 < Nat.card W →
    (∀ x : W, (H.induce {x}ᶜ).Connected) →
    (∀ x : W, 3 ≤ Nat.card (H.neighborSet x)) →
    ∃ m ∈ H.cycleLengths, ∃ m' ∈ H.cycleLengths, m < m' ∧ m' ≤ m + 2

lemma cycleLengths_coe_subset {V : Type} (G : SimpleGraph V) (G' : G.Subgraph) :
    G'.coe.cycleLengths ⊆ G.cycleLengths := by
  rintro m ⟨a, w, hw, rfl⟩
  exact ⟨(a : V), w.map G'.hom,
    (Walk.isCycle_map_iff_of_injective (f := G'.hom) Subgraph.hom_injective).mpr hw,
    Walk.length_map _ w⟩
end OMA.R_Erdos751_erdos_751_parts_i_R1
end
-- STEP Erdos751.erdos_751.parts.i.R1.H1
example : OMA.R_Erdos751_erdos_751_parts_i_R1.H1 := by
  unfold OMA.R_Erdos751_erdos_751_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos751.erdos_751.parts.i.R1.H1
-- STEP Erdos751.erdos_751.parts.i.R1.H2
example : OMA.R_Erdos751_erdos_751_parts_i_R1.H2 := by
  unfold OMA.R_Erdos751_erdos_751_parts_i_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos751.erdos_751.parts.i.R1.H2
-- END Erdos751.erdos_751.parts.i.R1

-- BEGIN Erdos757.erdos_757.variants.lowerBound.R1
section

-- Reduction Erdos757.erdos_757.variants.lowerBound.R1 of Erdős Problem 757 — lowerBound
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/757.lean (declaration Erdos757.erdos_757.variants.lowerBound)
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Source: Gyárfás and Lehel, Linear sets with five distinct differences among any four elements,
-- J. Combin. Theory Ser. B (1995). No new result is claimed.
--
-- Split.
--   H1 (the combinatorial heart, Gyárfás–Lehel, for finite sets of integers, in 3-AP-free form):
--      there is c > 1/2 such that every finite set of integers in which every 4-subset determines
--      at least five distinct positive differences contains a 3-AP-free subset of size at least c|A|.
--   H2 (Freiman-type transfer to the integers): for every finite A ⊆ ℝ there is an additive map
--      f : ℝ →+ ℝ, injective on A - A, sending A into ℤ.
-- Proved here (main):
--   * the difference condition forbids a + b = c + d with a, b, c, d distinct (B - B would have
--     at most 9 elements), so inside such a set a 3-AP-free subset is automatically Sidon;
--   * the difference condition, Sidon sets and cardinalities transfer along f;
--   * the admissible constants are bounded above by 1 (take A a singleton), so sSup > 1/2.

namespace OMA.R_Erdos757_erdos_757_variants_lowerBound_R1

open scoped Pointwise

/-- Gyárfás–Lehel, integer sets, 3-AP-free form. -/
def H1 : Prop := ∃ c : ℝ, 1 / 2 < c ∧ ∀ A : Set ℝ, A.Finite → A ⊆ Set.range ((↑) : ℤ → ℝ) →
  (∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard) →
  ∃ S ⊆ A, (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2 * y → x = z) ∧ c * A.ncard ≤ (S.ncard : ℝ)

/-- Transfer of a finite set of reals to the integers by an additive map injective on A - A. -/
def H2 : Prop := ∀ A : Set ℝ, A.Finite →
  ∃ f : ℝ →+ ℝ, Set.InjOn f (A - A) ∧ f '' A ⊆ Set.range ((↑) : ℤ → ℝ)

/-- A finite list of reals has at most its length many distinct entries. -/
theorem ncard_list_le (l : List ℝ) : ({x | x ∈ l} : Set ℝ).ncard ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : {x | x ∈ a :: l} = insert a {x | x ∈ l} := by
      ext x; simp
    rw [e]
    exact (Set.ncard_insert_le _ _).trans (by simp; omega)

/-- Inside a set where every 4-subset has at least five distinct positive differences,
a 3-AP-free subset is a Sidon set. -/
theorem sidon_of_apfree {A S : Set ℝ} (hSA : S ⊆ A)
    (hcond : ∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard)
    (hap : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2 * y → x = z) :
    IsSidon S := by
  intro a ha c hc b hb d hd h
  by_cases hac : a = c
  · left
    exact ⟨hac, by subst hac; linarith⟩
  by_cases had : a = d
  · right
    exact ⟨had, by subst had; linarith⟩
  exfalso
  by_cases hab : a = b
  · subst hab
    have e := hap c hc a ha d hd (by linarith)
    subst e
    exact hac (by linarith)
  by_cases hcd : c = d
  · subst hcd
    exact hab (hap a ha c hc b hb (by linarith))
  have hbc : b ≠ c := fun e => had (by linarith)
  have hbd : b ≠ d := fun e => hac (by linarith)
  have hBA : ({a, b, c, d} : Set ℝ) ⊆ A := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with e | e | e | e <;> rw [e]
    exacts [hSA ha, hSA hb, hSA hc, hSA hd]
  have hB4 : ({a, b, c, d} : Set ℝ).ncard = 4 := by
    have hl : ({a, b, c, d} : Set ℝ) = ↑([a, b, c, d].toFinset) := by
      ext x; simp
    rw [hl, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
    · rfl
    · simp [hab, hac, had, hbc, hbd, hcd]
  have hsub : ({a, b, c, d} : Set ℝ) - {a, b, c, d} ⊆
      {x | x ∈ [0, a - c, c - a, a - d, d - a, a - b, b - a, c - d, d - c]} := by
    rintro x ⟨u, hu, v, hv, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_singleton]
    rcases hu with e1 | e1 | e1 | e1 <;> rcases hv with e2 | e2 | e2 | e2 <;> rw [e1, e2] <;>
      repeat (first | (left; linarith) | right)
    all_goals linarith
  have h9 : (({a, b, c, d} : Set ℝ) - {a, b, c, d}).ncard ≤ 9 :=
    (Set.ncard_le_ncard hsub (List.finite_toSet _)).trans (ncard_list_le _)
  have h11 := hcond _ hBA hB4
  omega

/-- Admissible constants are at most 1. -/
theorem bdd : BddAbove {c : ℝ | Erdos757.IsAdmissible c} := by
  refine ⟨1, fun c hc => ?_⟩
  have hc' : Erdos757.IsAdmissible c := hc
  obtain ⟨S, hS, -, hcS⟩ := hc' (A := ({0} : Set ℝ)) (Set.finite_singleton 0) (by
    intro B hB hB4
    exfalso
    have h := Set.ncard_le_ncard hB (Set.finite_singleton 0)
    rw [Set.ncard_singleton] at h
    omega)
  have h1 : S.ncard ≤ 1 := by
    have h := Set.ncard_le_ncard hS (Set.finite_singleton 0)
    rwa [Set.ncard_singleton] at h
  rw [Set.ncard_singleton] at hcS
  have h' : (S.ncard : ℝ) ≤ 1 := by exact_mod_cast h1
  push_cast at hcS
  linarith

/-- The image of A ∩ f⁻¹ T under f, when T ⊆ f '' A. -/
theorem image_inter_preimage_eq {f : ℝ → ℝ} {A T : Set ℝ} (hT : T ⊆ f '' A) :
    f '' (A ∩ f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hT hy
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

theorem image_sub_eq (f : ℝ →+ ℝ) (B : Set ℝ) : f '' (B - B) = f '' B - f '' B := by
  ext y
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, (map_sub f u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u - v, ⟨u, hu, v, hv, rfl⟩, map_sub f u v⟩

theorem admissible (h1 : H1) (h2 : H2) : ∃ c : ℝ, 1 / 2 < c ∧ Erdos757.IsAdmissible c := by
  obtain ⟨c, hc, hH⟩ := h1
  refine ⟨c, hc, ?_⟩
  intro A hA hcond
  obtain ⟨f, hinj, hint⟩ := h2 A hA
  have hinjA : Set.InjOn f A := by
    intro x hx y hy hxy
    have h0 : f (x - y) = f (x - x) := by
      rw [map_sub, map_sub, hxy]
    have e := hinj (Set.sub_mem_sub hx hy) (Set.sub_mem_sub hx hx) h0
    linarith
  have hcond' : ∀ B' ⊆ f '' A, B'.ncard = 4 → 11 ≤ (B' - B').ncard := by
    intro B' hB' hB'4
    have hBA : A ∩ f ⁻¹' B' ⊆ A := Set.inter_subset_left
    have hfB : f '' (A ∩ f ⁻¹' B') = B' := image_inter_preimage_eq hB'
    have hB4 : (A ∩ f ⁻¹' B').ncard = 4 := by
      rw [← Set.ncard_image_of_injOn (hinjA.mono hBA), hfB, hB'4]
    have h11 := hcond _ hBA hB4
    rw [← hfB, ← image_sub_eq,
      Set.ncard_image_of_injOn (hinj.mono (Set.sub_subset_sub hBA hBA))]
    exact h11
  obtain ⟨S', hS'A, hap, hcard⟩ := hH (f '' A) (hA.image f) hint hcond'
  have hSA : A ∩ f ⁻¹' S' ⊆ A := Set.inter_subset_left
  have hfS : f '' (A ∩ f ⁻¹' S') = S' := image_inter_preimage_eq hS'A
  have hsid : IsSidon S' := sidon_of_apfree hS'A hcond' hap
  refine ⟨A ∩ f ⁻¹' S', hSA, ?_, ?_⟩
  · intro a ha b hb c hc d hd h
    rcases hsid (f a) ha.2 (f b) hb.2 (f c) hc.2 (f d) hd.2
        (by rw [← map_add, ← map_add, h]) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left
      exact ⟨hinjA ha.1 hb.1 e1, hinjA hc.1 hd.1 e2⟩
    · right
      exact ⟨hinjA ha.1 hd.1 e1, hinjA hc.1 hb.1 e2⟩
  · have e1 : (f '' A).ncard = A.ncard := Set.ncard_image_of_injOn hinjA
    have e2 : S'.ncard = (A ∩ f ⁻¹' S').ncard := by
      rw [← Set.ncard_image_of_injOn (hinjA.mono hSA), hfS]
    rw [e1, e2] at hcard
    exact hcard
end OMA.R_Erdos757_erdos_757_variants_lowerBound_R1
end
-- STEP Erdos757.erdos_757.variants.lowerBound.R1.H1
example : OMA.R_Erdos757_erdos_757_variants_lowerBound_R1.H1 := by
  unfold OMA.R_Erdos757_erdos_757_variants_lowerBound_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos757.erdos_757.variants.lowerBound.R1.H1
-- STEP Erdos757.erdos_757.variants.lowerBound.R1.H2
example : OMA.R_Erdos757_erdos_757_variants_lowerBound_R1.H2 := by
  unfold OMA.R_Erdos757_erdos_757_variants_lowerBound_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos757.erdos_757.variants.lowerBound.R1.H2
-- END Erdos757.erdos_757.variants.lowerBound.R1

-- BEGIN Erdos768.erdos_768.R1
section

-- Reduction Erdos768.erdos_768.R1 of Erdős Problem 768
-- Credit: @senamakel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The hypotheses are the three inputs of the argument in Eric Li, The Sylow Divisor Condition (arXiv:2606.24872,
-- an unrefereed preprint): the prime number theorem in logarithmic intervals, the lower bound and the upper bound.
-- Lean source of that argument: github.com/ericlisg/erdos768-lean (commit e46ab245f1e5eb2d1f0b184874c4e32e02ad16c9, Apache-2.0).
-- The main theorem here only passes from the two bounds to the density statement.

open scoped Classical
open Filter Asymptotics

namespace OMA.R_Erdos768_erdos_768_R1

/-- The prime number theorem in logarithmic intervals (Lemma 2.8 of the paper). -/
def H1 : Prop :=
  ∀ u δ : ℕ → ℝ, Tendsto u atTop atTop → (∀ᶠ n in atTop, (u n)⁻¹ ^ 2 ≤ δ n ∧ δ n ≤ 1) →
    Tendsto (fun n : ℕ =>
      (((Finset.Icc 1 ⌊Real.exp (u n)⌋₊).filter
        (fun p => Nat.Prime p ∧ Real.exp (u n - δ n) < (p : ℝ))).card : ℝ) /
      ((1 - Real.exp (-(δ n))) * Real.exp (u n) / (u n))) atTop (nhds 1)

/-- The lower bound, given Lemma 2.8. -/
def H2 : Prop :=
  (∀ u δ : ℕ → ℝ, Tendsto u atTop atTop → (∀ᶠ n in atTop, (u n)⁻¹ ^ 2 ≤ δ n ∧ δ n ≤ 1) →
    Tendsto (fun n : ℕ =>
      (((Finset.Icc 1 ⌊Real.exp (u n)⌋₊).filter
        (fun p => Nat.Prime p ∧ Real.exp (u n - δ n) < (p : ℝ))).card : ℝ) /
      ((1 - Real.exp (-(δ n))) * Real.exp (u n) / (u n))) atTop (nhds 1)) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    x * Real.exp (-(1 / (2 * Real.sqrt (Real.log 2)) + ε) *
        (Real.sqrt (Real.log x) * Real.log (Real.log x))) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ =>
        ∀ p : ℕ, p.Prime → p ∣ n → ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d % p = 1)).card : ℝ)

/-- The upper bound. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ =>
        ∀ p : ℕ, p.Prime → p ∣ n → ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d % p = 1)).card : ℝ) ≤
      x * Real.exp (-(1 / (2 * Real.sqrt (Real.log 2)) - ε) *
        (Real.sqrt (Real.log x) * Real.log (Real.log x)))

lemma count_eq (N : ℕ) :
    (Erdos768.erdos768Count N : ℝ) =
      (((Finset.Icc 1 ⌊(N : ℝ)⌋₊).filter (fun n : ℕ =>
        ∀ p : ℕ, p.Prime → p ∣ n → ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d % p = 1)).card : ℝ) := by
  rw [Nat.floor_natCast]
  unfold Erdos768.erdos768Count
  congr 2

lemma bound_lim (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      Real.exp (-(1 / (2 * Real.sqrt (Real.log 2)) + ε) * Erdos768.erdos768Scale N) ≤
        Erdos768.erdos768Density N)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      Erdos768.erdos768Density N ≤
        Real.exp (-(1 / (2 * Real.sqrt (Real.log 2)) - ε) * Erdos768.erdos768Scale N)) :
    Tendsto (fun N : ℕ => -Real.log (Erdos768.erdos768Density N) / Erdos768.erdos768Scale N)
      atTop (nhds (1 / (2 * Real.sqrt (Real.log 2)))) := by
  set c := 1 / (2 * Real.sqrt (Real.log 2)) with hc
  have hS : ∀ᶠ N : ℕ in atTop, 0 < Erdos768.erdos768Scale N := by
    have h1 : ∀ᶠ N : ℕ in atTop, Real.exp 1 < (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [h1] with N hN
    have h0 : 0 < (N : ℝ) := lt_trans (Real.exp_pos 1) hN
    have hl : 1 < Real.log (N : ℝ) := by
      rw [Real.lt_log_iff_exp_lt h0]; exact hN
    unfold Erdos768.erdos768Scale
    exact mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.log_pos hl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  filter_upwards [hS, hlow _ hε2, hup _ hε2] with N hSN hl hu
  have hdpos : 0 < Erdos768.erdos768Density N := lt_of_lt_of_le (Real.exp_pos _) hl
  have h1 := Real.log_le_log (Real.exp_pos _) hl
  have h2 := Real.log_le_log hdpos hu
  rw [Real.log_exp] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hSN]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hSN]; nlinarith
end OMA.R_Erdos768_erdos_768_R1
end
-- STEP Erdos768.erdos_768.R1.H2
example : OMA.R_Erdos768_erdos_768_R1.H2 := by
  unfold OMA.R_Erdos768_erdos_768_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos768.erdos_768.R1.H2
-- STEP Erdos768.erdos_768.R1.H3
example : OMA.R_Erdos768_erdos_768_R1.H3 := by
  unfold OMA.R_Erdos768_erdos_768_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos768.erdos_768.R1.H3
-- END Erdos768.erdos_768.R1

-- BEGIN Erdos773.erdos_773.R1
section

-- Reduction Erdos773.erdos_773.R1 of Erdős Problem 773
-- Credit: @Oceanswave

/-!
# Dyadic-Scale Sidon-of-Squares Reduction of Erdős Problem 773

Reduces Erdős Problem 773 (largest Sidon subset of `{1^2, 2^2, ..., N^2}` has size `≥ N^(1 - ε)`)
to dyadic scales `2 ^ k` with explicit square-sum Sidon characterization:
1. `H1`: **Monotonicity & Square-Sum Sidon Characterization** — `maxSidonSubsetCard` on
   `{1^2, ..., N^2}` is monotone in `N`, and any `A ⊆ [1, M]` avoiding non-trivial equal sums of
   two squares satisfies `A.card ≤ maxSidonSubsetCard {1^2, ..., M^2}`.
2. `H2`: **Dyadic-Scale Square-Sum Sidon Constructions** — for every `ε > 0`, eventually every
   `2 ^ k` admits a subset `A ⊆ [1, 2 ^ k]` of size `≥ (2 ^ k) ^ (1 - ε)` with no non-trivial
   `a^2 + b^2 = c^2 + d^2`.
-/

namespace OMA.R_Erdos773_erdos_773_R1

open Filter
open scoped Classical

/-- Monotonicity of `maxSidonSubsetCard` on `{1^2, ..., N^2}` and explicit square-sum
characterization of Sidon subsets of squares. -/
def H1 : Prop :=
  ∀ M N : ℕ, M ≤ N →
    Finset.maxSidonSubsetCard ((Finset.Icc 1 M).image (fun n : ℕ => n ^ 2)) ≤
      Finset.maxSidonSubsetCard ((Finset.Icc 1 N).image (fun n : ℕ => n ^ 2)) ∧
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      A.card ≤ Finset.maxSidonSubsetCard ((Finset.Icc 1 M).image (fun n : ℕ => n ^ 2))

/-- Dyadic-scale Sidon subsets of squares: for every `ε > 0`, eventually every `2 ^ k` admits
`A ⊆ [1, 2 ^ k]` of size at least `(2 ^ k) ^ (1 - ε)` with no non-trivial equal sums of two
squares. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      ((2 ^ k : ℕ) : ℝ) ^ (1 - ε) ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)
end OMA.R_Erdos773_erdos_773_R1
end
-- STEP Erdos773.erdos_773.R1.H1
example : OMA.R_Erdos773_erdos_773_R1.H1 := by
  unfold OMA.R_Erdos773_erdos_773_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos773.erdos_773.R1.H1
-- END Erdos773.erdos_773.R1
