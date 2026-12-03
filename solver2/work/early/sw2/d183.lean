import Mathlib
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option maxHeartbeats 40000

-- ANC S opg-monochromatic-reachability-vs-rainbow-triangles
section

/-!
# Monochromatic reachability vs rainbow triangles

Source: https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles
Credit: @LAPRAI

Problem (Sands, Sauer, Woodrow): let `G` be a tournament with edges colored from a set of three
colors. Is it true that `G` must have either a rainbow directed cycle of length three or a vertex
`v` so that every other vertex can be reached from `v` by a monochromatic (directed) path?
We state the positive answer.

## Encoding

* A tournament is a Mathlib `Digraph` on a finite vertex type with no loops and, for any two
  distinct vertices, exactly one of the two arcs between them.
* A 3-coloring of the arcs is a function `col : V → V → Fin 3`; only its values on arcs matter.
* A rainbow directed cycle of length three is `a → b → c → a` whose three arcs have pairwise
  distinct colors (such `a, b, c` are automatically distinct, since `G` has no loops and no
  pair of opposite arcs).
* `w` is reachable from `v` by a monochromatic directed path if for some color `k` there is a
  directed walk from `v` to `w` using only arcs of color `k` (`Relation.TransGen`); a shortest
  such walk is a path.
-/

namespace OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-- `G` is a tournament. -/
def IsTournament {V : Type} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ ∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u)

/-- **Sands–Sauer–Woodrow problem**, positive answer. -/
theorem main : ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w) := by
  sorry

end OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles


end

-- BEGIN opg-monochromatic-reachability-vs-rainbow-triangles.R1
section

/-!
# Reduction of the Sands–Sauer–Woodrow problem at the two-colour incidence boundary

Galeana-Sánchez and Rojas-Monroy, *Monochromatic paths and at most 2-coloured arc sets in
edge-coloured tournaments* (Graphs and Combinatorics 21, 2005, 307-317), proved the desired
alternative for tournaments in which no vertex is incident with edges of all three colours.
Georgakopoulos and Sprüssel later gave another proof (arXiv:0904.1967).

`H1` is that published special case. `H2` is the complementary open core: some vertex is
incident with all three colours. Incidence is direction-insensitive, while the colour of an
incoming arc `w → v` is read as `col w v`.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-- The published case: every vertex misses at least one of the three incident arc colours. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (∀ v : V, ¬ ∀ k : Fin 3, ∃ w : V,
      (G.Adj v w ∧ col v w = k) ∨ (G.Adj w v ∧ col w v = k)) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w)

/-- The complementary open case: some vertex is incident with all three colours. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (∃ v : V, ∀ k : Fin 3, ∃ w : V,
      (G.Adj v w ∧ col v w = k) ∨ (G.Adj w v ∧ col w v = k)) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w)
end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1
end
-- STEP opg-monochromatic-reachability-vs-rainbow-triangles.R1.H1
example : OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1.H1 := by
  unfold OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-monochromatic-reachability-vs-rainbow-triangles.R1.H1
-- END opg-monochromatic-reachability-vs-rainbow-triangles.R1

-- ANC S opg-partitioning-planar-digraphs
section

/-!
# The Two Color Conjecture

Source: https://www.openproblemgarden.org/op/partitioning_planar_digraphs
Credit: @pyaf

Conjecture (Neumann-Lara): if `G` is an orientation of a simple planar graph, then there is a
partition of `V(G)` into `{X₁, X₂}` so that the graph induced by `Xᵢ` is acyclic for `i = 1, 2`.

Conventions:
- An orientation of a simple graph is an oriented graph: a finite Mathlib `Digraph V` with no
  pair of opposite arcs, hence no loops (`IsOriented`, reused verbatim from
  `statements/opg-seymours-second-neighbourhood-conjecture.lean`). The simple graph it orients
  is its underlying graph `SimpleGraph.fromRel D.Adj`, in which `u ~ v` iff `u ≠ v` and
  `u → v` or `v → u`.
- A graph is planar if it has a plane drawing: distinct points of `ℝ²` for the vertices and,
  for every edge, an arc (a continuous injective image of `[0, 1]`) joining its endpoints,
  whose interior meets no vertex and no other edge's interior (`IsPlanar`, reused verbatim from
  `statements/wp-apex-graph.lean`).
- The subdigraph induced by `X` is acyclic if it has no directed cycle: no vertex of `X` reaches
  itself by a nonempty directed walk inside `X`.
- The partition is given by a map `c : V → Fin 2` with `Xᵢ = c⁻¹(i)`; as usual for colourings
  a part may be empty (equivalently, the dichromatic number is at most `2`).
-/

namespace OMA.S_opg_partitioning_planar_digraphs

/-- An oriented graph: no two opposite arcs (so also no loops). -/
def IsOriented {V : Type} (G : Digraph V) : Prop :=
  ∀ u v, G.Adj u v → ¬ G.Adj v u

/-- `G` has a plane drawing: vertices at distinct points, edges as arcs joining their endpoints,
with arc interiors avoiding all vertices and the interiors of all other arcs. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → ℝ × ℝ) (arc : G.edgeSet → C(unitInterval, ℝ × ℝ)),
    Function.Injective pos ∧
    (∀ e, Function.Injective (arc e)) ∧
    (∀ e, Sym2.map pos e.1 = s(arc e 0, arc e 1)) ∧
    (∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 → ∀ v, arc e t ≠ pos v) ∧
    (∀ e f, e ≠ f → ∀ s t : unitInterval, (s : ℝ) ∈ Set.Ioo 0 1 → (t : ℝ) ∈ Set.Ioo 0 1 →
      arc e s ≠ arc f t)

/-- The subdigraph of `G` induced by `X` has no directed cycle. -/
def IsAcyclicOn {V : Type} (G : Digraph V) (X : Set V) : Prop :=
  ∀ v ∈ X, ¬ Relation.TransGen (fun a b => a ∈ X ∧ b ∈ X ∧ G.Adj a b) v v

theorem main :
    ∀ (V : Type) [Fintype V] (G : Digraph V),
      IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
        ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {v | c v = i} := by
  sorry

end OMA.S_opg_partitioning_planar_digraphs


end

-- BEGIN opg-partitioning-planar-digraphs.R1
section

-- Reduction opg-partitioning-planar-digraphs.R1 of The Two Color Conjecture
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_partitioning_planar_digraphs_R1

open OMA.S_opg_partitioning_planar_digraphs

-- Elementary restriction of a plane drawing to an induced subgraph.
def H1 : Prop :=
  ∀ (V : Type) (G : Digraph V) (S : Set V),
    IsPlanar (SimpleGraph.fromRel G.Adj) →
      IsPlanar (SimpleGraph.fromRel (fun a b : S => G.Adj a.1 b.1))

-- Elementary dichromatic criticality lemma: a vertex with at most one
-- outneighbor or at most one inneighbor can always be colored last.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (v : V), IsOriented G →
    ((∀ a b, G.Adj v a → G.Adj v b → a = b) ∨
     (∀ a b, G.Adj a v → G.Adj b v → a = b)) →
    (∃ c : {x : V // x ≠ v} → Fin 2,
      ∀ i, IsAcyclicOn
        ({ Adj := fun a b : {x : V // x ≠ v} => G.Adj a.1 b.1 } : Digraph _)
        {x | c x = i}) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i}

-- Elementary strongly connected component gluing: a non-strongly-connected
-- graph is colorable whenever all its proper induced subgraphs are colorable.
-- Every directed cycle lies in one strongly connected component.
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    (¬ ∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ (S : Set V) [Fintype S], S ≠ Set.univ →
      ∃ c : S → Fin 2, ∀ i,
        IsAcyclicOn ({ Adj := fun a b : S => G.Adj a.1 b.1 } : Digraph S)
          {x | c x = i}) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i}

-- Remaining open core: strongly connected planar orientations of minimum
-- indegree and minimum outdegree at least two. Distinct neighbors express
-- the degree conditions without requiring a decidable adjacency relation.
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i}
end OMA.R_opg_partitioning_planar_digraphs_R1
end
-- STEP opg-partitioning-planar-digraphs.R1.H1
example : OMA.R_opg_partitioning_planar_digraphs_R1.H1 := by
  unfold OMA.R_opg_partitioning_planar_digraphs_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-partitioning-planar-digraphs.R1.H1
-- STEP opg-partitioning-planar-digraphs.R1.H2
example : OMA.R_opg_partitioning_planar_digraphs_R1.H2 := by
  unfold OMA.R_opg_partitioning_planar_digraphs_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-partitioning-planar-digraphs.R1.H2
-- STEP opg-partitioning-planar-digraphs.R1.H3
example : OMA.R_opg_partitioning_planar_digraphs_R1.H3 := by
  unfold OMA.R_opg_partitioning_planar_digraphs_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-partitioning-planar-digraphs.R1.H3
-- END opg-partitioning-planar-digraphs.R1

-- ANC S opg-saturation-in-the-hypercube
section

/-!
# Saturation in the Hypercube

Source: https://www.openproblemgarden.org/op/saturation_in_the_hypercube
Credit: @pyaf

Let `G` and `H` be graphs. A spanning subgraph `F` of `G` is `(G,H)`-saturated if `F` contains
no copy of `H` but `F + e` contains a copy of `H` for every edge `e ∈ E(G) \ E(F)`. Let
`sat(G,H)` be the minimum number of edges in a `(G,H)`-saturated graph, and let `Q_d` be the
`d`-dimensional hypercube.

Question (Morrison, Noel and Scott): For fixed `m ≥ 2`, is it true that `sat(Q_d,Q_m) / 2^d`
converges as `d → ∞`?

Formalization notes:
- The source page also asks two open-ended questions (determine `sat(Q_d, C_{2ℓ})`, and improve
  the bounds on `sat(Q_d,Q_m)`). Only the yes/no question above is stated; `main` asserts the
  affirmative answer, and a disproof refutes it.
- `Q_d` has vertex set `Fin d → Bool`, two vertices adjacent when they differ in exactly one
  coordinate (Hamming distance 1).
- A copy of `H` in `F` is a subgraph of `F` isomorphic to `H`: Mathlib's `IsContained H F`.
- A spanning subgraph of `G` is a `F : SimpleGraph V` with `F ≤ G`; adding the edge `uv` is
  `F ⊔ SimpleGraph.edge u v`. The number of edges is `F.edgeSet.ncard`.
- `sat` is the infimum over the (finite, nonempty for `d ≥ m`, since a maximal `Q_m`-free
  spanning subgraph is saturated) set of edge counts of saturated graphs.
-/

namespace OMA.S_opg_saturation_in_the_hypercube

open Filter
open scoped Topology

/-- The `d`-dimensional hypercube `Q_d`. -/
def hypercube (d : ℕ) : SimpleGraph (Fin d → Bool) :=
  SimpleGraph.fromRel fun x y => hammingDist x y = 1

/-- `F` is a `(G,H)`-saturated spanning subgraph of `G`. -/
def IsSaturated {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ¬ H.IsContained F ∧
    ∀ u v, G.Adj u v → ¬ F.Adj u v → H.IsContained (F ⊔ SimpleGraph.edge u v)

/-- `sat(G,H)`: the minimum number of edges of a `(G,H)`-saturated graph. -/
noncomputable def sat {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sInf {k | ∃ F : SimpleGraph V, IsSaturated G H F ∧ F.edgeSet.ncard = k}

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ L : ℝ,
    Tendsto (fun d : ℕ => (sat (hypercube d) (hypercube m) : ℝ) / 2 ^ d) atTop (𝓝 L) := by
  sorry

end OMA.S_opg_saturation_in_the_hypercube


end

-- BEGIN opg-saturation-in-the-hypercube.R1
section

/-!
Reduction opg-saturation-in-the-hypercube.R1: separate the exact small
saturation numbers from the limit statements (Morrison--Noel--Scott question:
for fixed m ≥ 2, does sat(Q_d, Q_m) / 2^d converge as d grows?).

* H1 (finite, exact): the small values sat(Q_2, Q_2) = 3, sat(Q_3, Q_2) = 8
  and sat(Q_3, Q_3) = 11. Each is a finite minimum over spanning subgraphs of
  a fixed cube; exhaustive exact enumeration (kept outside this file) gives
  these values. A step proof owes the finite formal verification.
* H2 (open, smallest case): from the two exact values at m = 2, the limit of
  sat(Q_d, Q_2) / 2^d exists. These exact saturated graphs are the seeds
  that product constructions lift to larger cubes; whether the ratio
  converges is the open content even for m = 2.
* H3 (open, general case): from the exact value sat(Q_3, Q_3) = 11, the
  limit of sat(Q_d, Q_m) / 2^d exists for every m ≥ 3.

No progress on the open limit halves H2 and H3 is claimed; three finite
values cannot decide a limit. The main theorem only routes each fixed m to
its seeded limit hypothesis.

Credit: muse-code / muse-wonder-full-1.0
-/

namespace OMA.R_opg_saturation_in_the_hypercube_R1

open Filter
open scoped Topology
open OMA.S_opg_saturation_in_the_hypercube

/-- Finite exact values: sat(Q_2, Q_2) = 3, sat(Q_3, Q_2) = 8, sat(Q_3, Q_3) = 11. -/
def H1 : Prop :=
  sat (hypercube 2) (hypercube 2) = 3 ∧ sat (hypercube 3) (hypercube 2) = 8 ∧
    sat (hypercube 3) (hypercube 3) = 11

/-- Open limit at m = 2, seeded by the exact small values. -/
def H2 : Prop :=
  sat (hypercube 2) (hypercube 2) = 3 → sat (hypercube 3) (hypercube 2) = 8 →
    ∃ L : ℝ, Tendsto (fun d : ℕ => (sat (hypercube d) (hypercube 2) : ℝ) / 2 ^ d) atTop (𝓝 L)

/-- Open limit at m ≥ 3, seeded by the exact value sat(Q_3, Q_3) = 11. -/
def H3 : Prop :=
  sat (hypercube 3) (hypercube 3) = 11 → ∀ m : ℕ, 3 ≤ m →
    ∃ L : ℝ, Tendsto (fun d : ℕ => (sat (hypercube d) (hypercube m) : ℝ) / 2 ^ d) atTop (𝓝 L)
end OMA.R_opg_saturation_in_the_hypercube_R1
end
-- STEP opg-saturation-in-the-hypercube.R1.H1
example : OMA.R_opg_saturation_in_the_hypercube_R1.H1 := by
  unfold OMA.R_opg_saturation_in_the_hypercube_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-saturation-in-the-hypercube.R1.H1
-- END opg-saturation-in-the-hypercube.R1

-- ANC S opg-strange-series
section

/-!
# The 3n+1 conjecture

Source: https://www.openproblemgarden.org/op/strange_series

Conjecture. Let f(n) = 3n + 1 if n is odd and n/2 if n is even. Let f(1) = 1. Assume we
start with some number n and repeatedly take the f of the current number. Prove that no
matter what the initial number is we eventually reach 1.

(Also called the Collatz conjecture, Ulam conjecture or Syracuse problem.)

Conventions:
* `f` is the map of the page on ℕ, with the special value f(1) = 1 (so 1 is a fixed
  point); n / 2 is exact division since it is only used for even n.
* The initial number ranges over the positive integers n ≥ 1. For n = 0 the map gives
  f(0) = 0 forever, so 0 is not a starting number in the intended sense.
* eventually reach 1: some iterate `f^[k] n` equals 1 (k = 0 allowed, covering n = 1).
-/

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_opg_strange_series

/-- The map of the page: f(1) = 1, f(n) = 3n + 1 for odd n, f(n) = n / 2 for even n. -/
def f (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n % 2 = 1 then 3 * n + 1 else n / 2

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, f^[k] n = 1 := by
  sorry

end OMA.S_opg_strange_series


end

-- BEGIN opg-strange-series.R1
section

-- Reduction opg-strange-series.R1 of The 3n+1 conjecture.
-- Credit: @marcusbuffett

/-!
# The 3n+1 conjecture from descent of every starting value

Classical reformulation (Terras 1976, Everett 1977; see Lagarias, *The 3x+1 problem and its
generalizations*, 1985): the conjecture holds as soon as every starting value `n > 1` has some
iterate below `n` (finite stopping time), by strong induction on `n`.

The descent is split by residue class modulo 32.

* `H1` (classical, elementary): descent for every `n > 1` outside the four classes
  `7, 15, 27, 31 (mod 32)`. Even `n` halve; `n = 4a + 1` reaches `3a + 1` in three steps;
  `n = 16a + 3` reaches `9a + 2` in six steps; `n = 32b + 11` and `n = 32b + 23` reach
  `27b + 10` and `27b + 20` in eight steps. This covers 28 of the 32 residue classes.
* `H2` (open core): descent for every `n > 1` in the classes `7, 15, 27, 31 (mod 32)`.

This is the standard residue-class (stopping time) reduction, not progress on the conjecture
itself: `H2` is still the full difficulty for one eighth of the integers.
-/

namespace OMA.R_opg_strange_series_R1

open OMA.S_opg_strange_series

/-- Descent outside the classes `7, 15, 27, 31 (mod 32)` (classical, elementary). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 32 ≠ 7 → n % 32 ≠ 15 → n % 32 ≠ 27 → n % 32 ≠ 31 →
    ∃ k : ℕ, f^[k] n < n

/-- Descent inside the classes `7, 15, 27, 31 (mod 32)` (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) →
    ∃ k : ℕ, f^[k] n < n

lemma f_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ f n := by
  unfold f
  split_ifs <;> omega

lemma iterate_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ f^[k] n := by
  induction k generalizing n with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (f_pos hn)
end OMA.R_opg_strange_series_R1
end
-- STEP opg-strange-series.R1.H1
example : OMA.R_opg_strange_series_R1.H1 := by
  unfold OMA.R_opg_strange_series_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-strange-series.R1.H1
-- END opg-strange-series.R1

-- ANC S opg-the-circular-embedding-conjecture
section

/-!
# The circular embedding conjecture

Source: https://www.openproblemgarden.org/op/the_circular_embedding_conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Conjecture (Haggard): every 2-connected graph may be embedded in a surface so that the boundary
of each face is a cycle.

Conventions:
* Graphs are finite simple graphs. 2-connected: at least 3 vertices, connected, and still
  connected after deleting any one vertex.
* An embedding in a closed surface all of whose faces are bounded by cycles is encoded
  combinatorially, as is standard (and as in the source's own argument for cubic graphs): a
  finite family of cycles of `G` (the face boundaries, repetitions allowed) covering every edge
  exactly twice, such that the surface obtained by gluing a disc to each cycle is a surface at
  every vertex, i.e. the link of each vertex `v` is a single cycle. The link of `v` has the edges
  at `v` as vertices and one edge for each face corner at `v` (the two edges of a face cycle
  through `v`); with the double cover it is 2-regular, so it is a single cycle iff it is
  connected. Conversely every cellular embedding with all faces bounded by cycles gives such a
  family.
-/

namespace OMA.S_opg_the_circular_embedding_conjecture

/-- 2-connectivity of a finite simple graph. -/
def TwoConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {v}ᶜ).Connected

/-- Two edges `e f` at `v` are consecutive at a corner of the face cycle `face i`. -/
def CornerAdj {V : Type} {G : SimpleGraph V} {k : ℕ} (face : Fin k → Σ u : V, G.Walk u u)
    (v : V) (e f : Sym2 V) : Prop :=
  ∃ i : Fin k, e ≠ f ∧ v ∈ e ∧ v ∈ f ∧ e ∈ (face i).2.edges ∧ f ∈ (face i).2.edges

/-- `G` has an embedding in a closed surface in which every face is bounded by a cycle. -/
def HasCircularEmbedding {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (face : Fin k → Σ u : V, G.Walk u u),
    (∀ i, (face i).2.IsCycle) ∧
    (∀ e ∈ G.edgeSet, {i : Fin k | e ∈ (face i).2.edges}.ncard = 2) ∧
    (∀ v : V, ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, v ∈ e → v ∈ f →
      Relation.ReflTransGen (CornerAdj face v) e f)

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), TwoConnected G → HasCircularEmbedding G := by
  sorry

end OMA.S_opg_the_circular_embedding_conjecture


end

-- BEGIN opg-the-circular-embedding-conjecture.R1
section

namespace OMA.R_opg_the_circular_embedding_conjecture_R1

open OMA.S_opg_the_circular_embedding_conjecture

def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  TwoConnected G → G.IsCycles → HasCircularEmbedding G

def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  TwoConnected G → ¬ G.IsCycles → HasCircularEmbedding G
end OMA.R_opg_the_circular_embedding_conjecture_R1
end
-- STEP opg-the-circular-embedding-conjecture.R1.H1
example : OMA.R_opg_the_circular_embedding_conjecture_R1.H1 := by
  unfold OMA.R_opg_the_circular_embedding_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-the-circular-embedding-conjecture.R1.H1
-- END opg-the-circular-embedding-conjecture.R1

-- ANC S opg-uniquely-hamiltonian-graphs
section

/-!
# R-regular graphs are not uniquely hamiltonian

Source: https://www.openproblemgarden.org/op/uniquely_hamiltonian_graphs
Credit: @lzvxck

The source: if `G` is a finite `r`-regular graph, where `r > 2`, then `G` is not uniquely
hamiltonian (a graph is uniquely hamiltonian if it contains precisely one Hamiltonian cycle).

Conventions: graphs are finite and simple. A Hamilton cycle is a cycle through every vertex;
two Hamilton cycles are different when their edge sets differ (so a cycle, its reversal and its
rotations count as the same cycle). Not uniquely hamiltonian is stated as: whenever `G` has a
Hamilton cycle, it has a second one.
-/

namespace OMA.S_opg_uniquely_hamiltonian_graphs

/-- `c` is a Hamilton cycle of `G`: a cycle visiting every vertex. -/
def IsHamiltonCycle {V : Type*} (G : SimpleGraph V) {v : V} (c : G.Walk v v) : Prop :=
  c.IsCycle ∧ ∀ w, w ∈ c.support

/-- **Regular graphs are not uniquely hamiltonian (Sheehan).** If `G` is a finite `r`-regular
graph with `r > 2` and `G` has a Hamilton cycle, then `G` has a second Hamilton cycle (with a
different edge set). -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), 2 < r → G.IsRegularOfDegree r →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset := by
  sorry

end OMA.S_opg_uniquely_hamiltonian_graphs


end

-- BEGIN opg-uniquely-hamiltonian-graphs.R1
section

-- Reduction opg-uniquely-hamiltonian-graphs.R1 of R-regular graphs are not uniquely hamiltonian.
-- Credit: @lzvxck
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split by the degree r: odd r (Thomason's parity argument), r >= 300 (Thomassen 1998),
-- r = 4 (Sheehan's conjecture proper) and the remaining even r with 6 <= r < 300.

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs

/-- Thomason's edge-parity argument: if every vertex of even degree lies on one edge `e` of a
Hamilton cycle `c`, then there is a second Hamilton cycle. This is the same statement as the step
LovaszPlummerConjecture.sheehan_conjecture.R1.H1; it covers every odd `r`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
      ∀ (e : Sym2 V), e ∈ c.edges →
        (∀ u, G.degree u % 2 ≠ 1 → u ∈ e) →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

/-- Thomassen (1998): regular graphs of degree at least 300 (the variant
LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), 300 ≤ r → G.IsRegularOfDegree r →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

/-- Sheehan's conjecture: the 4-regular case (LovaszPlummerConjecture.sheehan_conjecture). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

/-- The remaining even degrees `6 ≤ r < 300`. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), Even r → 6 ≤ r → r < 300 → G.IsRegularOfDegree r →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset
end OMA.R_opg_uniquely_hamiltonian_graphs_R1
end
-- STEP opg-uniquely-hamiltonian-graphs.R1.H1
example : OMA.R_opg_uniquely_hamiltonian_graphs_R1.H1 := by
  unfold OMA.R_opg_uniquely_hamiltonian_graphs_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-uniquely-hamiltonian-graphs.R1.H1
-- STEP opg-uniquely-hamiltonian-graphs.R1.H2
example : OMA.R_opg_uniquely_hamiltonian_graphs_R1.H2 := by
  unfold OMA.R_opg_uniquely_hamiltonian_graphs_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-uniquely-hamiltonian-graphs.R1.H2
-- END opg-uniquely-hamiltonian-graphs.R1

-- BEGIN opg-uniquely-hamiltonian-graphs.R1.H3.R1
section

-- Reduction of step opg-uniquely-hamiltonian-graphs.R1.H3 (the quartic case of
-- Sheehan's conjecture) into three strictly smaller instances.
-- H1 is the verified finite range (all orders at most 21 have been checked).
-- H2 is the bipartite subclass (Thomassen: minimum degree at least three suffices).
-- H3 is the remaining open core: nonbipartite graphs of order at least 22.

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V ≤ 21 → G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBipartite → G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    21 < Fintype.card V → ¬ G.IsBipartite → G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset
end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1
end
-- STEP opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2
example : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1.H2 := by
  unfold OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2
-- END opg-uniquely-hamiltonian-graphs.R1.H3.R1

-- BEGIN opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2.R1
section

-- A perfect matching in the bipartite graph outside the given cycle
-- leaves a spanning cubic graph containing that cycle.

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H2_R1

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBipartite → G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ K : SimpleGraph V, ∃ decK : DecidableRel K.Adj,
          letI := decK
          K ≤ G ∧ K.IsRegularOfDegree 3 ∧
            ∃ cK : K.Walk v v, IsHamiltonCycle K cK ∧
              cK.edges.toFinset = c.edges.toFinset

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj],
    K.IsRegularOfDegree 3 →
      ∀ (v : V) (c : K.Walk v v), IsHamiltonCycle K c →
        ∃ (w : V) (d : K.Walk w w), IsHamiltonCycle K d ∧
          d.edges.toFinset ≠ c.edges.toFinset
end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H2_R1
end
-- STEP opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2.R1.H1
example : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2.R1.H1
-- STEP opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2.R1.H2
example : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2.R1.H2
-- END opg-uniquely-hamiltonian-graphs.R1.H3.R1.H2.R1

-- BEGIN opg-uniquely-hamiltonian-graphs.R1.H4.R1
section

-- Reduction opg-uniquely-hamiltonian-graphs.R1.H4.R1 of step opg-uniquely-hamiltonian-graphs.R1.H4
-- Credit: @hiattco

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs
open scoped Classical

lemma ham_on_smaller {V : Type*} {G H : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : IsHamiltonCycle G c) (keep : ∀ e, e ∈ c.edges → e ∈ H.edgeSet) :
    IsHamiltonCycle H (c.transfer H keep) :=
  ⟨hc.1.transfer keep, fun x => by simpa only [Walk.support_transfer] using hc.2 x⟩

lemma ham_on_larger {V : Type*} {G H : SimpleGraph V} (h : H ≤ G)
    {v : V} {c : H.Walk v v} (hc : IsHamiltonCycle H c) :
    IsHamiltonCycle G (c.mapLe h) :=
  ⟨(Walk.isCycle_mapLe h).mpr hc.1,
    fun x => by simpa only [Walk.support_mapLe_eq_support] using hc.2 x⟩

lemma lift_second_cycle {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (h : H ≤ G) {v : V} (c : G.Walk v v)
    (keep : ∀ e, e ∈ c.edges → e ∈ H.edgeSet)
    (second : ∃ (w : V) (d : H.Walk w w), IsHamiltonCycle H d ∧
      d.edges.toFinset ≠ (c.transfer H keep).edges.toFinset) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  obtain ⟨w, d, hd, hne⟩ := second
  refine ⟨w, d.mapLe h, ham_on_larger h hd, ?_⟩
  simpa only [Walk.edges_mapLe_eq_edges, Walk.edges_transfer] using hne

/-- A spanning quartic subgraph can keep all edges of the prescribed cycle.
The classical construction takes a spanning 2-factor after removing the cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), Even r → 6 ≤ r → r < 300 → G.IsRegularOfDegree r →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ H : SimpleGraph V, H ≤ G ∧ H.IsRegularOfDegree 4 ∧
          ∀ e, e ∈ c.edges → e ∈ H.edgeSet

/-- The quartic Sheehan conjecture, as in the parent reduction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset
end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1
end
-- STEP opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1
example : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1.H1 := by
  unfold OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1
-- END opg-uniquely-hamiltonian-graphs.R1.H4.R1

-- ANC S wp-atiyah-conjecture-on-configurations
section

/-!
# Atiyah's conjecture on configurations
Source: Michael Atiyah, Configurations of points (2001), Conjecture 2.1.
Catalogue source: https://en.wikipedia.org/wiki/Atiyah_conjecture_on_configurations
Credit: @garrytaulu
-/

namespace OMA.S_wp_atiyah_conjecture_on_configurations

/-- Linear factor for the direction of a displacement, in the affine chart
with the north pole at infinity. The constant factor represents a homogeneous
linear factor whose root is at infinity. -/
noncomputable def directionFactor (d : Fin 3 → ℝ) : Polynomial ℂ :=
  let r := Real.sqrt ((d 0)^2 + (d 1)^2 + (d 2)^2)
  if r = d 2 then 1
  else Polynomial.C ((r - d 2 : ℝ) : ℂ) * Polynomial.X -
    Polynomial.C ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I)

/-- Column i lists the coefficients of the polynomial whose projective roots
are the directions from point i to each of the other points. -/
noncomputable def configurationMatrix {n : ℕ} (p : Fin n → Fin 3 → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun k i => (∏ j ∈ Finset.univ.erase i, directionFactor (p j - p i)).coeff k.val

theorem main : ∀ (n : ℕ) (p : Fin n → Fin 3 → ℝ), Function.Injective p →
    (configurationMatrix p).det ≠ 0 := by
  sorry

end OMA.S_wp_atiyah_conjecture_on_configurations


end

-- BEGIN wp-atiyah-conjecture-on-configurations.R1
section

-- Reduction wp-atiyah-conjecture-on-configurations.R1 of Atiyah's conjecture on configurations.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the collinear case, proved by Atiyah himself (2001): if the n points lie on a line with
-- direction u, every direction from a point is u or -u, so column i is a nonzero multiple of the
-- coefficients of F^(a i) G^(n-1-a i), with F, G the factors of u and -u and a i the number of
-- points beyond point i. The ranks a i are distinct and F, G have distinct roots on the Riemann
-- sphere, so these polynomials are linearly independent. H2 is the open rest: configurations
-- that do not lie on one line.

namespace OMA.R_wp_atiyah_conjecture_on_configurations_R1

open OMA.S_wp_atiyah_conjecture_on_configurations

/-- Atiyah's collinear case: distinct points on a line give a nonsingular matrix. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : Fin n → Fin 3 → ℝ), Function.Injective p →
    (∃ (c u : Fin 3 → ℝ) (t : Fin n → ℝ), u ≠ 0 ∧ ∀ j, p j = c + t j • u) →
      (configurationMatrix p).det ≠ 0

/-- The open core: configurations of distinct points not all on one line. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p : Fin n → Fin 3 → ℝ), Function.Injective p →
    ¬ (∃ (c u : Fin 3 → ℝ) (t : Fin n → ℝ), u ≠ 0 ∧ ∀ j, p j = c + t j • u) →
      (configurationMatrix p).det ≠ 0
end OMA.R_wp_atiyah_conjecture_on_configurations_R1
end
-- STEP wp-atiyah-conjecture-on-configurations.R1.H1
example : OMA.R_wp_atiyah_conjecture_on_configurations_R1.H1 := by
  unfold OMA.R_wp_atiyah_conjecture_on_configurations_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wp-atiyah-conjecture-on-configurations.R1.H1
-- END wp-atiyah-conjecture-on-configurations.R1

-- ANC S wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum
section

/-!
# Banach's problem – is there an ergodic system with simple Lebesgue spectrum?

Source: https://en.wikipedia.org/wiki/Stefan_Banach
(listed in https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics, citing
S. M. Ulam, *Problems in Modern Mathematics*, Wiley, 1964, p. 76).
Credit: @biondadave

Does there exist an ergodic measure-preserving system whose Koopman operator has simple
Lebesgue spectrum?

Formalization notes:
* A system is an invertible measure-preserving transformation `T` of a standard Borel
  probability space `(Ω, μ)`. Its Koopman operator `U f = f ∘ T` is unitary on `L²(μ)` (complex
  coefficients) and fixes the constants, so it acts on `L²₀(μ)`, the orthogonal complement of
  the constant functions. The spectrum of the system is, as usual, the spectrum of `U` on
  `L²₀(μ)`.
* "Simple Lebesgue spectrum" means: `U` restricted to `L²₀(μ)` is unitarily equivalent to
  multiplication by `z` on `L²(S¹, Lebesgue)`, i.e. (via Fourier series) to the bilateral shift
  on `ℓ²(ℤ)`. A unitary operator is unitarily equivalent to the bilateral shift iff some vector
  `f` has orbit `(Uⁿ f)_{n ∈ ℤ}` forming an orthonormal basis (a Hilbert basis) of the space.
  This is the form stated below: `orbit T hT f n = Uⁿ f`, and the orbit is orthonormal with
  dense span in `L²₀(μ)`.
* Ergodicity is required as in the source. (It is in fact implied by the spectral condition,
  since a Lebesgue spectrum has no eigenvalue `1` on `L²₀`.)
* A standard probability space with an atom carrying an ergodic `T` is a finite cycle, whose
  `L²₀` is finite dimensional, so such spaces never qualify; the statement is thus equivalent
  to the classical one on the unit interval with Lebesgue measure.
* `main` states the "yes" answer; a disproof is its negation.
-/

namespace OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Koopman operator `f ↦ f ∘ T` on `L²(μ)`. -/
noncomputable def koopman (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ) :
    Lp ℂ 2 μ → Lp ℂ 2 μ :=
  Lp.compMeasurePreserving T hT

/-- The orbit `n ↦ Uⁿ f` (`n ∈ ℤ`) of `f` under the Koopman operator `U` of `T`: forward
iterates of `U` for `n ≥ 0`, iterates of `U⁻¹ = (f ↦ f ∘ T⁻¹)` for `n < 0`. -/
noncomputable def orbit (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ) :
    ℤ → Lp ℂ 2 μ
  | Int.ofNat k => (koopman T hT)^[k] f
  | Int.negSucc k => (koopman T.symm (hT.symm T))^[k + 1] f

/-- `L²₀(μ)`: the orthogonal complement of the constant functions in `L²(μ)`. -/
noncomputable def L2zero (μ : Measure Ω) [IsFiniteMeasure μ] : Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ {(memLp_const (1 : ℂ) : MemLp (fun _ : Ω => (1 : ℂ)) 2 μ).toLp _})ᗮ

/-- Banach's problem: there is an ergodic invertible measure-preserving transformation of a
standard Borel probability space whose Koopman operator has simple Lebesgue spectrum on
`L²₀`, i.e. some `f` has orbit `(Uⁿ f)_{n ∈ ℤ}` forming a Hilbert basis of `L²₀(μ)`. -/
theorem main :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ),
      Ergodic T μ ∧
      ∃ f : Lp ℂ 2 μ, Orthonormal ℂ (orbit T hT f) ∧
        (Submodule.span ℂ (Set.range (orbit T hT f))).topologicalClosure = L2zero μ := by
  sorry

end OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum


end

-- BEGIN wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum.R1
section

-- Based on OpenAI, openai/math @3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1
open MeasureTheory OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum

def H1 : Prop :=
  let X := UnitAddCircle × UnitAddCircle × UnitAddCircle
  let m : Measure UnitAddCircle := AddCircle.haarAddCircle
  let μ : Measure X := m.prod (m.prod m)
  ∀ a : ℕ → C(X, ℂ), ((∀ i x, star (a i x) = a i x) ∧ (∀ i, ∫ x, a i x ∂μ = 0) ∧ (∀ i x, ‖a i x‖ ≤ 1)) →
    ∃ (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ),
      Orthonormal ℂ (orbit T hT f) ∧ (Submodule.span ℂ (Set.range (orbit T hT f))).topologicalClosure ≤ L2zero μ ∧
      ∀ i, (ContinuousMap.toLp 2 μ ℂ (a i)) ∈ (Submodule.span ℂ (Set.range (orbit T hT f))).topologicalClosure

def H2 : Prop :=
  let X := UnitAddCircle × UnitAddCircle × UnitAddCircle
  let m : Measure UnitAddCircle := AddCircle.haarAddCircle
  let μ : Measure X := m.prod (m.prod m)
  ∃ a : ℕ → C(X, ℂ), ((∀ i x, star (a i x) = a i x) ∧ (∀ i, ∫ x, a i x ∂μ = 0) ∧ (∀ i x, ‖a i x‖ ≤ 1)) ∧
    ∀ K : Submodule ℂ (Lp ℂ 2 μ), IsClosed (K : Set (Lp ℂ 2 μ)) →
      (∀ i, (ContinuousMap.toLp 2 μ ℂ (a i)) ∈ K) → L2zero μ ≤ K

def H3 : Prop :=
  let X := UnitAddCircle × UnitAddCircle × UnitAddCircle
  let m : Measure UnitAddCircle := AddCircle.haarAddCircle
  let μ : Measure X := m.prod (m.prod m)
  ∀ (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ),
    Orthonormal ℂ (orbit T hT f) → (Submodule.span ℂ (Set.range (orbit T hT f))).topologicalClosure = L2zero μ → Ergodic T μ
end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1
end
-- STEP wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum.R1.H2
example : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1.H2 := by
  unfold OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum.R1.H2
-- STEP wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum.R1.H3
example : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1.H3 := by
  unfold OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum.R1.H3
-- END wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum.R1

-- BEGIN wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum.R1.H1.R1
section
-- Adapted from OpenAI, openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1
open MeasureTheory Filter
open scoped Topology

def H1 : Prop :=
  let X := UnitAddCircle × UnitAddCircle × UnitAddCircle
  let m : Measure UnitAddCircle := AddCircle.haarAddCircle
  let μ : Measure X := m.prod (m.prod m)
  ∀ a : ℕ → C(X,ℂ), ((∀ i x, star (a i x) = a i x) ∧ (∀ i, ∫ x, a i x ∂μ = 0) ∧ (∀ i x, ‖a i x‖ ≤ 1)) →
    ∃ (A : ℕ → ℤ → C(X,X)) (p : ∀ n k, MeasurePreserving (A n k) μ μ) (v : ℕ → Lp ℂ 2 μ),
      let w := fun n k => Lp.compMeasurePreserving (A n k) (p n k) (v n)
      (∀ n x, A n 0 x = x) ∧ (∀ n (i j : ℤ) x, A n (i+j) x = A n i (A n j x)) ∧ (∀ k, CauchySeq (fun n => A n k)) ∧ CauchySeq v ∧
      (∀ k j : ℤ, ∀ᶠ n in atTop, inner ℂ (w n k) (w n j) = if k=j then 1 else 0) ∧
      (∀ k, ∀ᶠ n in atTop, inner ℂ ((memLp_const (1 : ℂ) : MemLp (fun _ : X => (1 : ℂ)) 2 μ).toLp _) (w n k) = 0) ∧
      ∀ i (ε : ℝ), 0 < ε → ∃ c : ℤ →₀ ℂ, ∀ᶠ n in atTop,
        dist (ContinuousMap.toLp 2 μ ℂ (a i)) (c.sum (fun k b => b • w n k)) ≤ ε

def H2 : Prop :=
  let X := UnitAddCircle × UnitAddCircle × UnitAddCircle
  let m : Measure UnitAddCircle := AddCircle.haarAddCircle
  let μ : Measure X := m.prod (m.prod m)
  ∀ (A : ℕ → ℤ → C(X,X)) (p : ∀ n k, MeasurePreserving (A n k) μ μ) (v : ℕ → Lp ℂ 2 μ),
    (∀ n x, A n 0 x = x) → (∀ n (i j : ℤ) x, A n (i+j) x = A n i (A n j x)) → (∀ k, CauchySeq (fun n => A n k)) → CauchySeq v →
    ∃ (T : X ≃ᵐ X) (h : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ), ∀ k : ℤ,
      Tendsto (fun n => Lp.compMeasurePreserving (A n k) (p n k) (v n)) atTop
        (𝓝 (match k with
          | .ofNat j => (Lp.compMeasurePreserving T h)^[j] f
          | .negSucc j => (Lp.compMeasurePreserving T.symm (h.symm T))^[j+1] f))

open OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum
end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1
end
-- STEP wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum.R1.H1.R1.H2
example : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1.H2 := by
  unfold OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum.R1.H1.R1.H2
-- END wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum.R1.H1.R1
