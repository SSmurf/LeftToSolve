import Mathlib
import FormalConjectures.ErdosProblems.«786»
import FormalConjectures.ErdosProblems.«787»
import FormalConjectures.ErdosProblems.«789»
import FormalConjectures.ErdosProblems.«80»
import FormalConjectures.ErdosProblems.«810»
import FormalConjectures.ErdosProblems.«813»
import FormalConjectures.ErdosProblems.«820»
import FormalConjectures.ErdosProblems.«821»
import FormalConjectures.ErdosProblems.«827»
import FormalConjectures.ErdosProblems.«82»
set_option maxHeartbeats 40000

-- BEGIN Erdos786.erdos_786.parts.ii.R1
section

-- Reduction Erdos786.erdos_786.parts.ii.R1 of Erdős Problem 786 — ii
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ disjoint-product and `o(1)`-synthesis reduction of Erdős Problem 786 (ii)

For any family of subsets `A ⊆ [1, N + 1]`:
1. Since `0 ∉ A`, cancelling the intersection `a ∩ b` shows `A.IsMulCardSet` reduces to checking
   equal products only on **disjoint** subsets `Disjoint a b`.
2. Using `Nat.findGreatest` on the threshold sequence `N₀ k`, uniform pure-`ℕ` density bounds
   `(k - 1) * N ≤ k * A.card` synthesize a single sequence `A : ℕ → Set ℕ` and an explicit
   error function `f N = 1 - (A N).ncard / N` with `f =o[atTop] 1`.

This eliminates `∃ A : ℕ → Set ℕ`, `∃ f : ℕ → ℝ`, `=o[atTop]`, `Set.ncard`, `ℝ`, and common
factors in `IsMulCardSet` completely.
-/

namespace OMA.R_Erdos786_erdos_786_parts_ii_R1

open Filter Erdos786

/-- Bridge: `Nat.findGreatest` sequence synthesis, `=o[atTop]` error construction, and `a ∩ b`
factor cancellation reduce `Erdos786.erdos_786.parts.ii` to pure-`ℕ` `Finset ℕ` existence. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ A : Finset ℕ,
      (∀ x ∈ A, 1 ≤ x ∧ x ≤ N + 1) ∧
      (k - 1) * N ≤ k * A.card ∧
      ∀ a b : Finset ℕ, a ⊆ A → b ⊆ A → Disjoint a b → a.prod id = b.prod id → a.card = b.card) →
  ∃ (A : ℕ → Set ℕ) (f : ℕ → ℝ) (_ : f =o[atTop] (1 : ℕ → ℝ)),
    ∀ N, A N ⊆ Set.Icc 1 (N + 1) ∧ (1 - f N) * N ≤ (A N).ncard ∧ (A N).IsMulCardSet

/-- Open core: for every `k ≥ 1`, for all sufficiently large `N`, there is a subset
`A ⊆ {1, ..., N + 1}` with `k * A.card ≥ (k - 1) * N` such that no two disjoint subsets of `A`
of different cardinalities have the same product. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ A : Finset ℕ,
      (∀ x ∈ A, 1 ≤ x ∧ x ≤ N + 1) ∧
      (k - 1) * N ≤ k * A.card ∧
      ∀ a b : Finset ℕ, a ⊆ A → b ⊆ A → Disjoint a b → a.prod id = b.prod id → a.card = b.card
end OMA.R_Erdos786_erdos_786_parts_ii_R1
end
-- STEP Erdos786.erdos_786.parts.ii.R1.H1
example : OMA.R_Erdos786_erdos_786_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos786_erdos_786_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos786.erdos_786.parts.ii.R1.H1
-- END Erdos786.erdos_786.parts.ii.R1

-- BEGIN Erdos787.erdos_787.variants.sanders.R1
section

/-!
Reduction of Erdős Problem 787 (Sanders' lower bound) into two cited inputs.

`Erdos787.erdos_787.variants.sanders` asks for `c > 0` with `(log n)^(1+c) ≤ g ℝ n` eventually.
Sanders [Sa21] proves this bound for sets of integers, and Choi [Ch71] observed that one may assume
`A ⊆ ℤ` without loss of generality (see also `Erdos787.erdos_787.variants.integers`, i.e.
`g ℤ n = g ℝ n`).

The splitting used here is exactly that of the literature: the analytic content is the bound for
integer sets (`H2`), and the remaining input is the transfer from `ℤ` back to `ℝ` (`H1`), which is
the non-trivial direction of Choi's observation. `main` assembles them.
-/

open Filter

namespace OMA.R_Erdos787_erdos_787_variants_sanders_R1

/-- Choi's transfer, in the direction needed for a lower bound: a bound valid for all sets of
`n` integers is also valid for all sets of `n` reals, because a finite set of reals can be replaced
by a Freiman-isomorphic set of integers without changing which subsets are sum-avoiding.
Implied by `g ℤ n = g ℝ n`. -/
def H1 : Prop := ∀ n : ℕ, Erdos787.g ℤ n ≤ Erdos787.g ℝ n

/-- Sanders [Sa21], *The Erdős-Moser sum-free set problem*: the lower bound
`(log n)^(1+c) ≤ g n`, stated for sets of integers. -/
def H2 : Prop := ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Real.log n ^ (1 + c) ≤ (Erdos787.g ℤ n : ℝ)
end OMA.R_Erdos787_erdos_787_variants_sanders_R1
end
-- STEP Erdos787.erdos_787.variants.sanders.R1.H1
example : OMA.R_Erdos787_erdos_787_variants_sanders_R1.H1 := by
  unfold OMA.R_Erdos787_erdos_787_variants_sanders_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos787.erdos_787.variants.sanders.R1.H1
-- STEP Erdos787.erdos_787.variants.sanders.R1.H2
example : OMA.R_Erdos787_erdos_787_variants_sanders_R1.H2 := by
  unfold OMA.R_Erdos787_erdos_787_variants_sanders_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos787.erdos_787.variants.sanders.R1.H2
-- END Erdos787.erdos_787.variants.sanders.R1

-- BEGIN Erdos789.erdos_789.variants.sq.R1
section

/-! The question whether h(n) = Theta(sqrt n) for the Erdős--Straus subset-sum threshold has two
halves. The upper bound h(n) = O(sqrt n) is the theorem of Straus (On a problem in combinatorial
number theory, J. Math. Sci. 1966); it is the catalogue's solved variant
Erdos789.erdos_789.variants.isBigO_sq. The lower bound sqrt n = O(h(n)) is the open part; it is
the catalogue's Erdos789.erdos_789.variants.sq_isBigO. -/

namespace OMA.R_Erdos789_erdos_789_variants_sq_R1

open Filter Asymptotics

/-- Straus's upper bound for the subset-sum threshold. -/
def H1 : Prop :=
  (fun n : ℕ ↦ (Erdos789.subsetSumThreshold n : ℝ)) =O[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ)

/-- The open lower bound of order sqrt n. -/
def H2 : Prop :=
  (fun n : ℕ ↦ Real.sqrt (n : ℝ)) =O[atTop] fun n : ℕ ↦ (Erdos789.subsetSumThreshold n : ℝ)
end OMA.R_Erdos789_erdos_789_variants_sq_R1
end
-- STEP Erdos789.erdos_789.variants.sq.R1.H1
example : OMA.R_Erdos789_erdos_789_variants_sq_R1.H1 := by
  unfold OMA.R_Erdos789_erdos_789_variants_sq_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos789.erdos_789.variants.sq.R1.H1
-- END Erdos789.erdos_789.variants.sq.R1

-- BEGIN Erdos80.erdos_80.parts.ii.R1
section

-- Reduction Erdos80.erdos_80.parts.ii.R1
-- Credit: @marcusbuffett

/-!
# Erdős 80 (ii): the dense range `c > 1/4`

A classical case: for `1/4 < c < 1/2` every graph on `n` vertices with at least `cn²` edges has
an edge in at least `(4c - 1) n` triangles. For an edge `uv` the common neighbourhood has at
least `deg u + deg v - n` vertices; summing over the edges and using Cauchy-Schwarz,
`Σ deg² ≥ 4e²/n`, gives a book of size `4e/n - n`. So `f_c(n) ≥ (4c-1)n`, which is far more than
`log n`. This is `H1`. The open core `H2` is the range `0 < c ≤ 1/4`, where Fox and Loh showed
that `f_c(n) ≤ n^{O(1/log log n)}` for `c < 1/4`.
-/

namespace OMA.R_Erdos80_erdos_80_parts_ii_R1
open Erdos80

/-- The dense range `1/4 < c < 1/2`, where a book of linear size is forced. -/
def H1 : Prop :=
  ∀ c : ℝ, 1 / 4 < c → c < 1 / 2 →
    (fun n : ℕ ↦ (f c n : ℝ)) ≫ (fun n : ℕ ↦ Real.log n)

/-- The open core: the sparse range `0 < c ≤ 1/4`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 / 4 →
    (fun n : ℕ ↦ (f c n : ℝ)) ≫ (fun n : ℕ ↦ Real.log n)
end OMA.R_Erdos80_erdos_80_parts_ii_R1
end
-- STEP Erdos80.erdos_80.parts.ii.R1.H1
example : OMA.R_Erdos80_erdos_80_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos80_erdos_80_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos80.erdos_80.parts.ii.R1.H1
-- END Erdos80.erdos_80.parts.ii.R1

-- BEGIN Erdos810.erdos_810.R1
section

-- Reduction Erdos810.erdos_810.R1 of Erdős Problem 810
-- Credit: @Oceanswave

/-!
# Dyadic-Scale and Isolated-Vertex Padding Reduction of Erdős Problem 810

Reduces Erdős Problem 810 (existence of dense `n`-vertex graphs with `≥ ε n^2` edges and an
`n`-edge-coloring where every `C_4` is rainbow) to power-of-two vertex counts `2 ^ k`:
1. `H1`: **Isolated-Vertex Padding Preserving Edge Count and `C_4`-Rainbow Coloring** — any
   `m`-vertex `C_4`-rainbow-colored graph (`1 ≤ m ≤ n`) embeds into `Fin n` with identical edge
   count and preserved `C_4`-rainbow coloring using `n` colors.
2. `H2`: **Power-of-Two Dense `C_4`-Rainbow Constructions** — existence of `ε > 0` such that
   eventually every `Fin (2 ^ k)` admits a graph with `≥ ε (2 ^ k)^2` edges and a `C_4`-rainbow
   `2 ^ k`-coloring.
-/

namespace OMA.R_Erdos810_erdos_810_R1

open Filter
open scoped Classical

/-- Isolated-vertex padding preserves edge count and `C_4`-rainbow edge colorings when extending
from `Fin m` to `Fin n` (`1 ≤ m ≤ n`). -/
def H1 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    ∀ (G : SimpleGraph (Fin m)) (color : Fin m → Fin m → Fin m),
      Erdos810.C4RainbowColoring G color →
      ∃ (G' : SimpleGraph (Fin n)) (color' : Fin n → Fin n → Fin n),
        G.edgeSet.ncard = G'.edgeSet.ncard ∧ Erdos810.C4RainbowColoring G' color'

/-- Power-of-two dense `C_4`-rainbow graphs: there exists `ε > 0` such that eventually every
`2 ^ k` admits a graph on `Fin (2 ^ k)` with at least `ε * (2 ^ k)^2` edges and a `C_4`-rainbow
`2 ^ k`-coloring. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop,
    ∃ (G : SimpleGraph (Fin (2 ^ k))) (color : Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k)),
      ε * ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) ∧ Erdos810.C4RainbowColoring G color
end OMA.R_Erdos810_erdos_810_R1
end
-- STEP Erdos810.erdos_810.R1.H1
example : OMA.R_Erdos810_erdos_810_R1.H1 := by
  unfold OMA.R_Erdos810_erdos_810_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos810.erdos_810.R1.H1
-- END Erdos810.erdos_810.R1

-- BEGIN Erdos813.erdos_813.variants.bucic_sudakov.R1
section

-- Reduction Erdos813.erdos_813.variants.bucic_sudakov.R1 of Erdős Problem 813 — bucic sudakov
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Bucić–Sudakov, split at the exponent `5/12`

`h n` is the least clique number of a graph on `n` vertices in which every `7` vertices contain a
triangle (equivalently, in the complement, every `7` vertices contain an independent set of size
`3`).  Bucić and Sudakov prove `h n ≫ n^{5/12 - o(1)}`, stated here as
`∀ ε > 0, ∀ᶠ n, n^{5/12 - ε} ≤ h n`.

The quantifier over `ε` splits into two ranges in which the two sides of the inequality behave very
differently:

* `H1` is the range `ε ≥ 5/12`, where the exponent `5/12 - ε` is non-positive, so `n^{5/12 - ε}` is
  bounded by `1` for `n ≥ 1` and it suffices to know that `h n` is at least `1` — the trivial
  counting bound coming from the graph itself.  No probabilistic construction is needed.
* `H2` is the range `0 < ε < 5/12`, where the exponent is positive and the whole strength of the
  Bucić–Sudakov argument (their `n^{5/12 - o(1)}` lower bound) is required.

Splitting the exponent range isolates the regime where the estimate is essentially free from the
regime where the construction has to be used.
-/

namespace OMA.R_Erdos813_erdos_813_variants_bucic_sudakov_R1

open Filter Erdos813

/-- The regime `ε ≥ 5/12`: the exponent `5/12 - ε` is non-positive. -/
def H1 : Prop :=
  ∀ ε : ℝ, 5 / 12 ≤ ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (5 / 12 - ε : ℝ) ≤ (h n : ℝ)

/-- The regime `0 < ε < 5/12`: the exponent is positive, so this is the real content. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 5 / 12 → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (5 / 12 - ε : ℝ) ≤ (h n : ℝ)
end OMA.R_Erdos813_erdos_813_variants_bucic_sudakov_R1
end
-- STEP Erdos813.erdos_813.variants.bucic_sudakov.R1.H1
example : OMA.R_Erdos813_erdos_813_variants_bucic_sudakov_R1.H1 := by
  unfold OMA.R_Erdos813_erdos_813_variants_bucic_sudakov_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos813.erdos_813.variants.bucic_sudakov.R1.H1
-- STEP Erdos813.erdos_813.variants.bucic_sudakov.R1.H2
example : OMA.R_Erdos813_erdos_813_variants_bucic_sudakov_R1.H2 := by
  unfold OMA.R_Erdos813_erdos_813_variants_bucic_sudakov_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos813.erdos_813.variants.bucic_sudakov.R1.H2
-- END Erdos813.erdos_813.variants.bucic_sudakov.R1

-- BEGIN Erdos813.erdos_813.variants.erdos_hajnal.R1
section

/-! The Erdős and Hajnal bounds n^(1/3) ≪ h(n) ≪ n^(1/2), split into their two halves. The
upper bound is the construction of Erdős and Hajnal. The lower bound follows from the stronger
bound n^(2/5) ≪ h(n), a special case of Bucić and Sudakov, Large independent sets from local
considerations (arXiv 2007.03667), which is formalized as the catalogue's
Erdos813.erdos_813.variants.lower. -/

namespace OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1
open Filter Asymptotics

/-- Erdős and Hajnal: the upper bound h(n) ≪ n^(1/2). -/
def H1 : Prop := (fun n : ℕ ↦ (Erdos813.h n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ))

/-- The lower bound n^(1/3) ≪ h(n). -/
def H2 : Prop := (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) =O[atTop] (fun n : ℕ ↦ (Erdos813.h n : ℝ))
end OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1
end
-- STEP Erdos813.erdos_813.variants.erdos_hajnal.R1.H2
example : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1.H2 := by
  unfold OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos813.erdos_813.variants.erdos_hajnal.R1.H2
-- END Erdos813.erdos_813.variants.erdos_hajnal.R1

-- BEGIN Erdos82.erdos_82.R1
section

-- Reduction Erdos82.erdos_82.R1 of Erdős Problem 82
-- Credit: @Oceanswave

/-!
# Dyadic-Scale Vertex-Subset Reduction of Erdős Problem 82

Reduces Erdős Problem 82 (`F(n) / log n → ∞`, where `F(n)` is the largest integer such that every
`n`-vertex graph contains a regular induced subgraph on at least `F(n)` vertices) into two exact,
lossless components:
1. `H1`: **Dyadic-Scale Monotonicity & Subgraph Bridge** — if for every `M : ℕ`, eventually in `k`
   every graph on `Fin (2 ^ k)` has a `d`-regular induced vertex subset `S : Finset (Fin (2 ^ k))`
   of size `≥ M * k`, then `F(n) / log n → ∞`.
2. `H2`: **Dyadic-Scale Regular Induced Vertex-Subset Core** — the elementary `Finset` statement
   on powers of two `2 ^ k`.
-/

namespace OMA.R_Erdos82_erdos_82_R1

open Filter SimpleGraph
open scoped Classical

/-- Dyadic-scale monotonicity and vertex-subset bridge: linear-in-`k` regular induced vertex
subsets in all graphs on `2 ^ k` vertices imply `Erdos82.F n / Real.log n → ∞`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ G : SimpleGraph (Fin (2 ^ k)),
      ∃ S : Finset (Fin (2 ^ k)),
        M * k ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d) →
  Tendsto (fun n : ℕ => (Erdos82.F n : ℝ) / Real.log (n : ℝ)) atTop atTop

/-- Dyadic-scale regular induced vertex-subset core: for every `M : ℕ`, for all sufficiently large
`k`, every graph on `2 ^ k` vertices contains a subset `S` of at least `M * k` vertices whose
induced subgraph is regular. -/
def H2 : Prop :=
  ∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ G : SimpleGraph (Fin (2 ^ k)),
      ∃ S : Finset (Fin (2 ^ k)),
        M * k ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d
end OMA.R_Erdos82_erdos_82_R1
end
-- STEP Erdos82.erdos_82.R1.H1
example : OMA.R_Erdos82_erdos_82_R1.H1 := by
  unfold OMA.R_Erdos82_erdos_82_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos82.erdos_82.R1.H1
-- END Erdos82.erdos_82.R1

-- BEGIN Erdos820.erdos_820.variants.erdos_lower.R1
section

-- Reduction Erdos820.erdos_820.variants.erdos_lower.R1 of Erdős Problem 820 — erdos lower
-- Credit: @MrZaow
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2) ≤
      (((Finset.range (n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ n)).card : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∏ p ∈ (Finset.range (n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ n), p) <
      Erdos820.H n ^ 2

lemma two_pow_card_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    2 ^ S.card ≤ ∏ p ∈ S, p := by
  calc 2 ^ S.card = ∏ _p ∈ S, (2 : ℕ) := (Finset.prod_const 2).symm
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' hS

lemma log_div_log_log_sq_tendsto :
    Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set K : ℝ := max M 1
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hMK : M ≤ K := le_max_left M 1
  refine ⟨Nat.ceil (Real.exp ((16 * K) ^ 2 + 20)), fun n hn => ?_⟩
  have hN_le : Real.exp ((16 * K) ^ 2 + 20) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.ceil_le.mp hn)
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hN_le
  set u : ℝ := Real.log (n : ℝ)
  have hu_ge : (16 * K) ^ 2 + 20 ≤ u := by
    dsimp [u]
    exact (Real.le_log_iff_exp_le hn_pos).mpr hN_le
  have hu20 : 20 ≤ u := by linarith [sq_nonneg (16 * K)]
  have hu_pos : 0 < u := by linarith
  have hexp2 : Real.exp 2 < u := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos 1]
  have hlogu_gt : 2 < Real.log u := (Real.lt_log_iff_exp_lt hu_pos).mpr hexp2
  have hlogu_pos : 0 < Real.log u := by linarith
  have hsr_pos : 0 < Real.sqrt (Real.sqrt u) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu_pos)
  have hlog_sr : Real.log (Real.sqrt (Real.sqrt u)) ≤ Real.sqrt (Real.sqrt u) := by
    linarith [Real.log_le_sub_one_of_pos hsr_pos]
  have hlog_eq : Real.log (Real.sqrt (Real.sqrt u)) = Real.log u / 4 := by
    rw [Real.log_sqrt (Real.sqrt_nonneg u), Real.log_sqrt hu_pos.le]
    ring
  have hlogu_le : Real.log u ≤ 4 * Real.sqrt (Real.sqrt u) := by linarith
  have hlogu_sq_le : Real.log u ^ 2 ≤ 16 * Real.sqrt u := by
    have hsq : Real.log u ^ 2 ≤ (4 * Real.sqrt (Real.sqrt u)) ^ 2 := by
      nlinarith [hlogu_pos, hlogu_le]
    have hsr_sq : (4 * Real.sqrt (Real.sqrt u)) ^ 2 = 16 * Real.sqrt u := by
      calc (4 * Real.sqrt (Real.sqrt u)) ^ 2 = 16 * Real.sqrt (Real.sqrt u) ^ 2 := by ring
        _ = 16 * Real.sqrt u := by rw [Real.sq_sqrt (Real.sqrt_nonneg u)]
    linarith
  have hsqrt_u_ge : 16 * K ≤ Real.sqrt u := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hdiv : Real.sqrt u / 16 ≤ u / Real.log u ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hlogu_pos)]
    have hmul : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    nlinarith [Real.sqrt_nonneg u]
  linarith
end OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1
end
-- STEP Erdos820.erdos_820.variants.erdos_lower.R1.H2
example : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1.H2 := by
  unfold OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos820.erdos_820.variants.erdos_lower.R1.H2
-- END Erdos820.erdos_820.variants.erdos_lower.R1

-- BEGIN Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1
section

/-! Prachar's shifted-prime construction (1955, Satz 2). The analytic input is
a divisor-rich modulus with uniform progression bounds. The finite averaging
step can be carried out by grouping its divisors into dyadic intervals and
pigeonholing the cofactor of a shifted prime. We absorb the dyadic loss here. -/
namespace OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1
open Finset Real Filter
open scoped Topology

/-- The primorial with one exceptional prime removed, and its progression bounds. -/
def H1 : Prop :=
  ∃ a A : ℝ, 0 < a ∧ 1 ≤ A ∧ ∃ᶠ K : ℕ in atTop, ∃ X : ℕ, K ≤ X ∧
    log X ≤ A * log K * log (log K) ∧
    exp (a * log K / log (log K)) ≤ (K.divisors.card:ℝ) ∧ (∀ d ∈ K.divisors, (X:ℝ) ≤ A * d * log X *
    (((range (X+1)).filter (fun p => p.Prime ∧ d ∣ p-1)).card:ℝ))

/-- A finite counting statement, with no hypothesis about asymptotic prime distribution. -/
def H2 : Prop :=
  ∀ K X : ℕ, 2 ≤ K → K ≤ X → ∀ A : ℝ, 1 ≤ A → (∀ d ∈ K.divisors, (X:ℝ) ≤ A * d * log X *
    (((range (X+1)).filter (fun p => p.Prime ∧ d ∣ p-1)).card:ℝ)) →
    ∃ n : ℕ, K ≤ n ∧ n ≤ K*X ∧ (K.divisors.card:ℝ) ≤
      2 * ((Nat.log 2 K:ℝ)+1) * A * log X *
      (((range (n+2)).filter (fun p => p.Prime ∧ p-1 ∣ n)).card:ℝ)

private lemma absorb (a A : ℝ) (ha : 0<a) (hA : 1≤A) :
    ∀ᶠ L : ℝ in atTop, 6*A^2*L^3 ≤ exp (a*L/(2*log L)) := by
  let C := |log (6*A^2)| + 3
  have cp : 0<C := by dsimp [C]; positivity
  have small := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (div_pos ha (mul_pos (by norm_num : (0:ℝ)<2) cp))
  filter_upwards [small,tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop 0] with L h l1 L0
  change ‖(log L)^(2:ℝ)‖ ≤ a/(2*C) * ‖L^(1:ℝ)‖ at h
  rw [Real.rpow_two,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg L0.le] at h
  have sm : 2*C*(log L)^2 ≤ a*L := by
    calc
      _ ≤ 2*C*(a/(2*C)*L) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  change 1≤log L at l1
  have l0 : 0<log L := by linarith
  have coeff : log (6*A^2) + 3*log L ≤ C*log L := by
    have hh := le_mul_of_one_le_right (abs_nonneg (log (6*A^2))) l1
    dsimp [C]
    linarith [le_abs_self (log (6*A^2))]
  have prodpos : 0<6*A^2*L^3 := by positivity
  rw [← Real.log_le_log_iff prodpos (Real.exp_pos _),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ C*log L*(2*log L) := mul_le_mul_of_nonneg_right coeff (by positivity)
    _ = 2*C*(log L)^2 := by ring
    _ ≤ _ := sm
end OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1
end
-- STEP Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H2
example : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H2
-- END Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1

-- BEGIN Erdos821.erdos_821.variants.lichtman.R1
section

/-! Theorem 1.1 of J. D. Lichtman, arXiv:2211.09641, allows any
smoothness exponent greater than 15/(32 sqrt(e)). Use 284312/1000000
and choose products of t^(284312+1) primes. Counting the possible
totients loses at most a factor of t to the power of the subset size.

The finite pigeonhole formulation and the binomial bound are adapted
from OpenAI, OAI/NumberTheory/TotientFibers/FiniteFiber.lean,
commit adc7f1241b42e322a6451854ab7e4b4c146bf78a, under Apache-2.0. -/
namespace OMA.R_Erdos821_erdos_821_variants_lichtman_R1
open Finset Filter Erdos821
open scoped Classical

/-- A fixed-exponent consequence of Lichtman's smooth shifted prime theorem. -/
def H1 : Prop := ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ,
  (x:ℝ)^((999999:ℝ)/1000000) ≤ P.card ∧ ∀ p ∈ P, p.Prime ∧ p≤x ∧
    ∀ q : ℕ, q.Prime → q ∣ p-1 → (q:ℝ) ≤ (x:ℝ)^((284312:ℝ)/1000000)

/-- Count products of distinct primes by the range of their totient. -/
def H2 : Prop := ∀ (P : Finset ℕ) (X B k : ℕ) (z : ℝ),
  (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p≤X) →
  (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p-1 → q≤B) → 0≤z →
  ((Nat.log 2 (X^k)+1:ℕ):ℝ)^B*z < (P.card.choose k : ℝ) →
  ∃ n : ℕ, 0<n ∧ n≤X^k ∧ z < g n

theorem binomial_ge_ratio {M k : ℕ} (hkM : k ≤ M) :
    ((M : ℝ) / k) ^ k ≤ (M.choose k : ℝ) := by
  have hid : (∏ j ∈ Finset.range k, ((M - j : ℕ) : ℝ) / (k - j : ℕ)) =
      (M.choose k : ℝ) := by
    rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hfact : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    exact mul_div_cancel_left₀ _ hfact
  calc
    ((M : ℝ) / k) ^ k = ∏ j ∈ Finset.range k, ((M : ℝ) / k) := by simp [div_pow]
    _ ≤ ∏ j ∈ Finset.range k, ((M - j : ℕ) : ℝ) / (k - j : ℕ) := by
      apply Finset.prod_le_prod (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hjM : j ≤ M := hjk.le.trans hkM
      have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
      have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_le j).trans_lt hjk
      rw [Nat.cast_sub hjM, Nat.cast_sub hjk.le, div_le_div_iff₀ hkpos (sub_pos.mpr hjk')]
      nlinarith [mul_nonneg (sub_nonneg.mpr hkM') (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    _ = (M.choose k : ℝ) := hid



lemma encoded_totients {t a b : ℕ} (ha : a ≤ t) (hb : b+4 ≤ t) :
    (Nat.log 2 ((t^a)^(t^(b+1)))+1)^(t^b) ≤ t^(t^(b+1)) := by
  let k := t^(b+1)
  have t2 : 2 ≤ t := by omega
  have t1 : 1 ≤ t := by omega
  have power : (t^a)^k ≤ 2^(t*(a*k)) := by
    calc
      _ ≤ ((2^t)^a)^k := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ = _ := by simp only [←pow_mul,Nat.mul_assoc]
  have logle := Nat.log_mono_right (b:=2) power
  rw [Nat.log_pow (by decide)] at logle
  have base : Nat.log 2 ((t^a)^k)+1 ≤ t^(b+4) := by
    have mt : t*(a*k) ≤ t*(t*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
    have eq : t*(t*k) = t^(b+3) := by dsimp [k]; rw [show b+3=b+1+1+1 by omega,pow_succ t (b+1+1),pow_succ t (b+1)]; ring
    have hpos : 1 ≤ t^(b+3) := one_le_pow₀ t1
    have hmul := Nat.mul_le_mul_left (t^(b+3)) t2
    rw [show b+4=b+3+1 by omega,pow_succ]
    omega
  calc
    _ ≤ (t^(b+4))^(t^b) := Nat.pow_le_pow_left base _
    _ = t^((b+4)*t^b) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ t1 (by rw [pow_succ]; simpa [Nat.mul_comm] using Nat.mul_le_mul_right (t^b) hb)

lemma grid_power (t a m : ℕ) (ha : 0<a) :
    ((t^a:ℕ):ℝ)^((m:ℝ)/a) = ((t^m:ℕ):ℝ) := by
  rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg t)]
  have az : (a:ℝ)≠0 := by exact_mod_cast ha.ne'
  rw [show (a:ℝ)*((m:ℝ)/a) = m by field_simp,Real.rpow_natCast]
end OMA.R_Erdos821_erdos_821_variants_lichtman_R1
end
-- STEP Erdos821.erdos_821.variants.lichtman.R1.H2
example : OMA.R_Erdos821_erdos_821_variants_lichtman_R1.H2 := by
  unfold OMA.R_Erdos821_erdos_821_variants_lichtman_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos821.erdos_821.variants.lichtman.R1.H2
-- END Erdos821.erdos_821.variants.lichtman.R1

-- BEGIN Erdos827.erdos_827.variants.n_five_le.R1
section

/-!
# Erdős 827: five points with distinct circumradii

Martínez and Roldán-Pensado, “Points defining triangles with distinct
circumradii” (2015), Theorem 1.2, state the bound 37. The counting argument
in §3 of arXiv:1402.6276 counts pairs of equal-radius triangles sharing one
vertex. A pair can also share an edge; its union then leaves the fifth
point undetermined.

The first step records the fixed-chord geometry. The second is a finite
color-counting statement addressing both kinds of overlap. The remaining
geometric case is a point incident with thirteen distinct triangles of a
single circumradius. -/
namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Triangle circumradii are well defined; at most two third vertices
complete a fixed chord to a triangle of any specified radius. -/
def H1 : Prop := ∀ X : Finset ℝ², InGeneralPosition (X:Set ℝ²) →
  ∃ c : Finset ℝ²→ℝ,
    (∀ T⊆X,T.card=3 → ∀ r, c T=r ↔ OnCircleOfRadius T r) ∧
    ∀ B⊆X,B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2

/-- A triple coloring with at most two completions per fixed pair and at most
twelve equal-colored triangles at any one vertex has five rainbow vertices. -/
def H2 : Prop := ∀ (X : Finset ℝ²) (c : Finset ℝ²→ℝ), X.card=37 →
  (∀ B⊆X,B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) →
  (∀ a∈X,∀ r,(((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card≤12) →
  ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))

/-- The geometric dense case: thirteen triangles of the same radius have a
common vertex. A rainbow five-set may use any of the 37 vertices. -/
def H3 : Prop := ∀ (X : Finset ℝ²), X.card=37 → InGeneralPosition (X:Set ℝ²) →
  ∀ a∈X,∀ r,13≤(((X.erase a).powersetCard 2).filter
    (fun B => OnCircleOfRadius (insert a B) r)).card →
  ∃ Y⊆X,Y.card=5 ∧ HasDistinctCircumradii Y
end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1
end
-- STEP Erdos827.erdos_827.variants.n_five_le.R1.H1
example : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.H1 := by
  unfold OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos827.erdos_827.variants.n_five_le.R1.H1
-- STEP Erdos827.erdos_827.variants.n_five_le.R1.H2
example : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.H2 := by
  unfold OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos827.erdos_827.variants.n_five_le.R1.H2
-- END Erdos827.erdos_827.variants.n_five_le.R1
