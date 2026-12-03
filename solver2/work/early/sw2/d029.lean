import Mathlib
import FormalConjectures.ErdosProblems.«101»
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
set_option maxHeartbeats 40000

-- ANC R Erdos101.erdos_101.R2
section

-- Reduction Erdos101.erdos_101.R2 of Erdős Problem 101
-- Credit: @ubuwaits

/-!
# Triangle ratios on four-point lines

Choose three ordered points x, y, z on each selected line. Write z = a x + b y
with a + b = 1. Store a on the xz pair, b on the yz pair, and d = b/a on the
xy pair. When all three pairs of a triangle occur, possibly on three different
lines, its ratio is a(x,z) d(x,y) / b(y,z). A change of projective chart
introduces vertex factors that cancel around the triangle.

The first step asks whether four-point density forces a dense family of triples
with boundedly many triangle ratios. The second handles arbitrary linear
families of collinear triples with boundedly many ratios. A linear family
has at most one record with any specified pair of entries in fixed positions.
-/

namespace OMA.R_Erdos101_erdos_101_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Filter Asymptotics
open scoped Classical

/-- Extract a positive density of ordered triples on distinct four-point lines
so that the ratios on triangles formed from their pairs take boundedly many values. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ*(S.card : ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ η*(S.card : ℝ)^2 ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
    ∃ a b d : S → S → ℝˣ,
      (∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) ∧
    ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x,y,w) ∈ T) →
      (∃ w, (x,w,z) ∈ T) → (∃ w, (w,y,z) ∈ T) → a x z * d x y / b y z ∈ K

/-- A linear family of collinear triples with boundedly many triangle ratios
has subquadratic size, uniformly in the actual ratio values. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T : Finset (S × S × S), ExplicitDisjoint T → ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∀ K : Finset ℝˣ, K.card ≤ k → (∀ x y z, (∃ w, (x,y,w) ∈ T) →
      (∃ w, (x,w,z) ∈ T) → (∃ w, (w,y,z) ∈ T) → a x z * d x y / b y z ∈ K) →
      (T.card : ℝ) < δ*(S.card : ℝ)^2
end OMA.R_Erdos101_erdos_101_R2
end

-- ANC R Erdos101.erdos_101.R2.H1.R3
section

-- Reduction Erdos101.erdos_101.R2.H1.R3 of step Erdos101.erdos_101.R2.H1 (Erdős Problem 101)
-- Credit: @Salofe

/-!
# Extraction of a barycentric triple system, and the bounded-ratio core

The step asks, for a planar point set `S` with no five points on a line and at least
`δ |S|²` lines through exactly four of its points, for a family `T` of at least `η |S|²` collinear
triples with barycentric coefficient functions `a`, `b`, `d` whose triangle ratios
`a x z * d x y / b y z` take boundedly many values.

* `H1` (the extraction, a lemma): such an `S` carries a family `T₀` of at least `η₀ |S|²`
  collinear triples of distinct points, one on each of that many four-point lines, in which
  every triple is determined by any two of its entries, together with coefficient functions
  with `a + b = 1`, `a • x + b • y = z` and `d = b / a` on every triple `(x, y, z)` of `T₀`.
  (Pick three of the four points on each line; the coefficients are the barycentric coordinates
  of the third point, and they are units because the three points are distinct.)
* `H2` (the open core): every such family `T₀` has a subfamily `T` of at least `η |S|²` triples
  whose triangle ratios lie in a set of at most `k` values, with `k` and `η` depending only on
  the density `η₀`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Filter Asymptotics
open scoped Classical

/-- Extraction of a linear-density triple system with barycentric coefficient functions. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ N₀ : ℕ,
    ∀ S : Finset ℝ², N₀ ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ*(S.card : ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ η₀*(S.card : ℝ)^2 ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
    ∃ a b d : S → S → ℝˣ,
      ∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2

/-- The open core: a dense barycentric triple system has a dense subsystem with boundedly many
triangle ratios. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀*(S.card : ℝ)^2 ≤ T₀.card →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η*(S.card : ℝ)^2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x,y,w) ∈ T) →
        (∃ w, (x,w,z) ∈ T) → (∃ w, (w,y,z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3
end

-- ANC R Erdos101.erdos_101.R2.H1.R3.H2.R1
section

/-!
# Non-vertical triple extraction for bounded triangle-ratio subsystems

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3.H2` by eliminating vertical triples:

1. `H1` (vertical-triple elimination): since distinct vertical lines are pairwise disjoint on `S`
   and each triple in `T₀` supplies three distinct collinear points of `S` on its unique line,
   at most `|S| / 3` triples of `T₀` have `(e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0`, leaving a dense
   subfamily `T₁ ⊆ T₀` of size `≥ (η₀ / 2) |S|^2` with `(e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0`.
2. `H2` (bounded triangle-ratio core on non-vertical barycentric triples): extract `T ⊆ T₁`
   of density `η` whose triangle ratios `a x z * d x y / b y z` lie in a set of size `≤ k`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Vertical-triple elimination for a dense barycentric collinear-triple system. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T₁ ⊆ T₀, (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ T₁.card ∧
      ∀ e ∈ T₁, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0

/-- Bounded triangle-ratio subsystem extraction from a non-vertical barycentric triple system. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → η₀ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K


end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1
end

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R2
section

/-!
# Auxiliary Structural Decomposition (`R2`) for `Erdos101.erdos_101.R2.H1.R3.H2.R1.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical
open Finset
open MvPolynomial
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → η₀ * (S.card : ℝ) ^ 2 ≤ T₁.card →
  (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
  line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
  ∀ a b d : S → S → ℝˣ,
  (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
  (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
  d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
  ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
  ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
  (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R2.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R2.H1
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R2.H2
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R2.H2
-- END Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R2

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R3
section

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos101.erdos_101.R2.H1.R3.H2.R1.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical
open Finset
open MvPolynomial
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → η₀ * (S.card : ℝ) ^ 2 ≤ T₁.card →
  (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
  line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
  ∀ a b d : S → S → ℝˣ,
  (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
  (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
  d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
  ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
  ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
  (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R3.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R3.H1
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R3.H2
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R3.H2
-- END Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R3

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4
section

/-!
# Melchior's inequality as a premise (`Erdos101.R2.H1.R3.H2.R1.H2.R4`)

The step concerns a planar set `S` with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality for `S` available as a premise; the glue discharges it
from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality for `S` as a premise. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → η₀ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H1
-- END Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R1
section

/-!
# Counting triples with distinct first lines (`R2.H1.R3.H2.R1.H2.R4.H2.R1`)

`H1` is a counting lemma: if a family `T` of triples of points of `S` is injective under
`t ↦ line[t.1, t.2.1]`, then it is injective under `t ↦ (t.1, t.2.1)`, so `T.card ≤ S.card ^ 2`.

`H2` is the step `R2.H1.R3.H2.R1.H2.R4.H2` with the bound `T₁.card ≤ S.card ^ 2` for its triple family as an additional premise.
`main` discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- A family of triples with pairwise distinct first lines has at most `S.card ^ 2` members. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    T.card ≤ S.card ^ 2

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → η₀ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      T₁.card ≤ S.card ^ 2 →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R1.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R1.H1
-- END Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R1

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R2
section

-- Reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R2
-- Credit: @Dolcruz

/-!
# Three-coordinate minimum-degree core extraction for Melchior-augmented non-vertical triples

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4.H2` by isolating a three-coordinate
minimum-degree peeling step on finite triple families `T₁ ⊆ S × S × S`:

1. `H1`: Maximizing the linear potential
   `Φ(T) = |T| - (η₀ / 6) * |S| * (|π₁(T)| + |π₂(T)| + |π₃(T)|)` over subsets `T ⊆ T₁` yields a
   subfamily `T₂ ⊆ T₁` retaining at least `(η₀ / 2) * |S|²` triples in which every active element
   in each coordinate appears in at least `(η₀ / 6) * |S|` triples of `T₂`.
2. `H2`: The Melchior-augmented triangle-ratio subsystem extraction equipped with the uniform
   three-coordinate minimum-degree lower bound `(η₀ / 3) * |S|` on every triple in `T₂`.

Because `T₂ ⊆ T₁` preserves `ExplicitDisjoint`, line injectivity, non-verticality, and the
barycentric relations `a, b, d` (and any `T ⊆ T₂` satisfies `T ⊆ T₁`), `H2` is no stronger than
the parent step while giving linear degree in every coordinate at every active vertex.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Every dense triple family `T₁ ⊆ S × S × S` contains a subfamily `T₂ ⊆ T₁` of density `η₀ / 2`
whose active vertices have degree at least `(η₀ / 6) * |S|` in every coordinate. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∀ S : Finset ℝ², ∀ T₁ : Finset (S × S × S),
    η₀ * (S.card : ℝ) ^ 2 ≤ T₁.card →
    ∃ T₂ ⊆ T₁, (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ T₂.card ∧
      ∀ e ∈ T₂,
        (η₀ / 6) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 6) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 6) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card

/-- Melchior-augmented triangle-ratio subsystem extraction with uniform linear minimum degree in
all three coordinates. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ T₂ : Finset (S × S × S), ExplicitDisjoint T₂ → η₀ * (S.card : ℝ) ^ 2 ≤ T₂.card →
      (T₂ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₂, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
      (∀ e ∈ T₂,
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₂, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₂ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R2
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R2.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R2.H1
-- END Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R2

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5
section

-- Reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5 of step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2
-- Credit: @Dolcruz

/-!
# Three-Coordinate Minimum-Degree Core Extraction for Non-Vertical Barycentric Triples (`R2.H1.R3.H2.R1.H2.R5`)

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1.H2` by isolating a three-coordinate
minimum-degree peeling step on finite triple families `T₁ ⊆ S × S × S`:

1. `H1` (Three-coordinate minimum-degree core extraction): maximizing the linear potential
   `Φ(T) = |T| - (η₀ / 6) * |S| * (|π₁(T)| + |π₂(T)| + |π₃(T)|)` over subsets `T ⊆ T₁` yields a
   subfamily `T₂ ⊆ T₁` retaining at least `(η₀ / 2) * |S|²` triples in which every active element
   in each of the three coordinates appears in at least `(η₀ / 6) * |S|` triples of `T₂`.
2. `H2` (Bounded triangle-ratio subsystem extraction from a minimum-degree non-vertical core):
   the parent problem equipped with the uniform three-coordinate minimum-degree lower bound
   `(η₀ / 3) * |S|` on every triple in `T₂`.

Because `T₂ ⊆ T₁` preserves `ExplicitDisjoint`, line injectivity, non-verticality, and the
barycentric relations `a, b, d` (and any `T ⊆ T₂` satisfies `T ⊆ T₁`), `H2` is no stronger than
the parent step while giving linear degree in every coordinate at every active vertex.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Every dense triple family `T₁ ⊆ S × S × S` contains a subfamily `T₂ ⊆ T₁` of density `η₀ / 2`
whose active vertices have degree at least `(η₀ / 6) * |S|` in every coordinate. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∀ S : Finset ℝ², ∀ T₁ : Finset (S × S × S),
    η₀ * (S.card : ℝ) ^ 2 ≤ T₁.card →
    ∃ T₂ ⊆ T₁, (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ T₂.card ∧
      ∀ e ∈ T₂,
        (η₀ / 6) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 6) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 6) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card

/-- Bounded triangle-ratio subsystem extraction from a non-vertical barycentric triple system
with uniform linear minimum degree in all three coordinates. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₂ : Finset (S × S × S), ExplicitDisjoint T₂ → η₀ * (S.card : ℝ) ^ 2 ≤ T₂.card →
      (T₂ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₂, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
      (∀ e ∈ T₂,
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₂, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₂ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H1
-- END Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R2
section

/-!
# Reduction of bounded-ratio barycentric core extraction via 3-coloring and minimum-degree peeling

We split `OMA.R_Erdos101_erdos_101_R2_H1_R3.H2` into:
1. `H1`: Passing from any dense triple family `T₀ ⊆ S³` of pairwise distinct entries to a
   3-colored, high-minimum-degree core `T₁ ⊆ T₀` retaining at least `1/54` of the density with
   every active vertex in each coordinate having degree at least `(η₀ / 162) * |S|`.
2. `H2`: Extracting the bounded-ratio subfamily `T ⊆ T₁` with `|K| ≤ k` from such a 3-colored
   high-minimum-degree core `T₁`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Every dense family `T₀` of pairwise-distinct triples on `S` contains a 3-colored
high-minimum-degree core `T₁ ⊆ T₀` with `(η₀ / 54) * |S|² ≤ |T₁|`. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∀ S : Finset ℝ², ∀ T₀ : Finset (S × S × S),
    η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
    (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) →
    ∃ T₁ ⊆ T₀, (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card ∧
      (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ T₁,
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card)

/-- Bounded-ratio core extraction from a 3-colored high-minimum-degree barycentric triple system. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      (∀ e ∈ T₁,
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H1
-- END Erdos101.erdos_101.R2.H1.R3.H2.R2

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1
section

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ T₁ : Finset (S × S × S),
    (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (T₁.filter (fun e => (e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0)).card ≤ S.card

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ T₁ : Finset (S × S × S),
    (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (T₁.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)).card ≤ S.card

def H3 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T' : Finset (S × S × S), ExplicitDisjoint T' → (η₀ / 108) * (S.card : ℝ) ^ 2 ≤ T'.card →
      (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T', e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ c : S → Fin 3, ∀ e ∈ T', c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T', (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T' ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H1
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H2
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H2
-- END Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R1
section

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open SimpleGraph.TripartiteFromTriangles

def H1 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S

def H2 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S

def H3 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T' : Finset (S × S × S), ExplicitDisjoint T' → (η₀ / 108) * (S.card : ℝ) ^ 2 ≤ T'.card →
      (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T', e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ c : S → Fin 3, ∀ e ∈ T', c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T', (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T' ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K)
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R1
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R1.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R1.H1
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R1.H2
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R1.H2
-- END Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R1

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R2
section

/-!
# Melchior's inequality as a premise (`Erdos101.R2.H1.R3.H2.R2.H2.R1.H3.R2`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ T' : Finset (S × S × S), ExplicitDisjoint T' → (η₀ / 108) * (S.card : ℝ) ^ 2 ≤ T'.card →
      (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T', e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ c : S → Fin 3, ∀ e ∈ T', c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T', (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T' ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R2.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R2.H1
-- END Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R2

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R2
section

/-!
# Auxiliary Structural Decomposition (`R2`) for `Erdos101.erdos_101.R2.H1.R3.H2.R2.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical
open Finset
open MvPolynomial
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
  (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
  line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
  (∀ e ∈ T₁,
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
  ∀ a b d : S → S → ℝˣ,
  (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
  (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
  d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
  ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
  ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
  (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R2.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R2.H1
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R2.H2
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R2.H2
-- END Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R2

-- BEGIN Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3
section

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos101.erdos_101.R2.H1.R3.H2.R2.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical
open Finset
open MvPolynomial
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
  (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
  line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
  (∀ e ∈ T₁,
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
  ∀ a b d : S → S → ℝˣ,
  (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
  (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
  d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
  ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
  ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
  (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K
end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3
end
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H1
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H1
-- STEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H2
example : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H2
-- END Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3
