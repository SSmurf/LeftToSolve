import Mathlib
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option maxHeartbeats 40000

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

-- ANC S wp-bipartite-graph
section

/-!
# Do crown graphs require the longest word-representants among bipartite graphs?

Source: https://en.wikipedia.org/wiki/Bipartite_graph (open problem listed with the article; see also
https://en.wikipedia.org/wiki/Word-representable_graph, Open problems, and M. Glen, S. Kitaev,
A. Pyatkin, On the representation number of a crown graph, Discrete Appl. Math. 244 (2018))
Credit: @sntntHb

The source asks: is it true that out of all bipartite graphs, crown graphs require longest
word-representants?

Definitions from the source (Word-representable graph): letters `a` and `b` alternate in a word `w`
if, after removing from `w` all letters but the copies of `a` and `b`, one obtains `abab...` or
`baba...`. A graph `G = (V, E)` is word-representable if there is a word `w` over the alphabet `V`
such that `a` and `b` alternate in `w` iff `ab` is an edge. A graph is `k`-representable if it is
represented by a word having exactly `k` copies of each letter; the representation number of `G` is
the minimum such `k` (it is `∞` for a graph that is not word-representable). The crown graph
`H_{n,n}` is the complete bipartite graph `K_{n,n}` with the edges of a perfect matching removed.

## Encoding

* `Alternate w a b`: the subword of `w` consisting of the copies of `a` and `b` has no two equal
  adjacent letters (that is, it reads `abab...` or `baba...`).
* `IsRepresentedBy G k w`: every vertex occurs exactly `k` times in `w`, and for distinct `a`, `b`,
  `a` and `b` alternate in `w` iff `G.Adj a b`.
* `representationNumber G : ℕ∞` is the least `k ≥ 1` with such a word (`⊤` if there is none).
  Since all representing words of one graph with `k` copies of each letter have the same length
  `k * |V|`, longer word-representants means a larger representation number among graphs with the
  same number of vertices.
* A bipartite graph is a graph with a proper `2`-colouring (`G.Colorable 2`).
* Crown graphs have an even number `2n` of vertices; the proposition formalized is that every
  bipartite graph on `2n` vertices has representation number at most that of the crown graph
  `H_{n,n}` on `2n` vertices, for every `n`.
-/

namespace OMA.S_wp_bipartite_graph

variable {V : Type} [DecidableEq V]

/-- Letters `a` and `b` alternate in `w`: deleting all other letters leaves `abab...` or `baba...`. -/
def Alternate (w : List V) (a b : V) : Prop :=
  List.IsChain (· ≠ ·) (w.filter (fun x => decide (x = a ∨ x = b)))

/-- The word `w` has exactly `k` copies of each letter and represents `G`. -/
def IsRepresentedBy (G : SimpleGraph V) (k : ℕ) (w : List V) : Prop :=
  (∀ v : V, w.count v = k) ∧ ∀ a b : V, a ≠ b → (G.Adj a b ↔ Alternate w a b)

/-- The representation number of `G` (`⊤` if `G` is not word-representable). -/
noncomputable def representationNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ k : ℕ, 0 < k ∧ r = k ∧ ∃ w : List V, IsRepresentedBy G k w}

/-- The crown graph `H_{n,n}`: `K_{n,n}` on `Fin n ⊕ Fin n` minus the perfect matching
`{inl i, inr i}` (`inl i` and `inr j` are adjacent iff `i ≠ j`; no other edges). -/
def crownGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | Sum.inl i, Sum.inr j => i ≠ j
    | _, _ => False

/-- **Open problem.** Among bipartite graphs, crown graphs require the longest word-representants:
every bipartite graph on `2n` vertices has representation number at most that of `H_{n,n}`. -/
theorem main : ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W], Fintype.card W = 2 * n →
    ∀ G : SimpleGraph W, G.Colorable 2 →
      representationNumber G ≤ representationNumber (crownGraph n) := by
  sorry

end OMA.S_wp_bipartite_graph


end

-- BEGIN wp-bipartite-graph.R1
section

/-!
# Word representation of bipartite graphs and crown extremality

The upper bounds for orders up to six, order eight, and larger even orders are
separate. On the lower-bound side, a crown on at least two vertices contains a
nonedge and therefore cannot have a uniform representant of multiplicity one.
The remaining crown lower bounds start at order eight.

The bounds used here are from Colbrook and Drysdale, *Crown graphs maximise the
representation number of bipartite graphs*, arXiv:2609.35842, Corollary 1.2 and
Appendix A. Their Apache-2.0 Lean development is at
https://github.com/miinadietrich/crown_graphs_maximise.
-/

namespace OMA.R_wp_bipartite_graph_R1

open OMA.S_wp_bipartite_graph

/-- Bipartite graphs with at most six vertices have a two-uniform representant. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
  Fintype.card V ≤ 6 → G.Colorable 2 → ∃ w, IsRepresentedBy G 2 w

/-- Bipartite graphs with eight vertices have a three-uniform representant. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
  Fintype.card V = 8 → G.Colorable 2 → ∃ w, IsRepresentedBy G 3 w

/-- The general upper bound, restricted to the larger even orders. -/
def H3 : Prop := ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
  5 ≤ n → Fintype.card V = 2 * n → G.Colorable 2 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧ ∃ w, IsRepresentedBy G k w

/-- The crown lower bounds beyond the elementary nonedge bound. -/
def H4 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ k : ℕ, 0 < k →
  ∀ w, IsRepresentedBy (crownGraph n) k w → (if n = 4 then 3 else (n + 1) / 2) ≤ k

theorem upper {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (hw : ∃ w, IsRepresentedBy G k w) : representationNumber G ≤ k :=
  sInf_le ⟨k, hk, rfl, hw⟩

private theorem empty_value {V : Type} [DecidableEq V] [IsEmpty V] (G : SimpleGraph V) :
    representationNumber G = 1 := by
  apply le_antisymm
  · exact upper (by decide : 0 < (1 : ℕ))
      ⟨[], fun v => isEmptyElim v, fun a => isEmptyElim a⟩
  · apply le_sInf
    rintro _ ⟨k, hk, rfl, _⟩
    exact_mod_cast hk

private theorem nodup_of_single {V : Type} [DecidableEq V] {w : List V}
    (h : ∀ v, w.count v = 1) : w.Nodup :=
  List.nodup_iff_count.mpr fun v => (h v).le

private theorem crown_two_le {n : ℕ} (hn : 0 < n) : 2 ≤ representationNumber (crownGraph n) := by
  let i : Fin n := ⟨0, hn⟩
  let a : Fin n ⊕ Fin n := .inl i
  let b : Fin n ⊕ Fin n := .inr i
  have hab : a ≠ b := by simp [a, b]
  have hnonedge : ¬ (crownGraph n).Adj a b := by simp [crownGraph, a, b]
  apply le_sInf
  rintro _ ⟨k, hk, rfl, w, hw⟩
  suffices 2 ≤ k by exact_mod_cast this
  by_contra! h
  have hk1 : k = 1 := by omega
  have hnw : w.Nodup := nodup_of_single (fun v => (hw.1 v).trans hk1)
  apply hnonedge ((hw.2 _ _ hab).mpr ?_)
  exact List.Pairwise.isChain (hnw.filter _)

private theorem crown_lower (hl : H4) {n : ℕ} (hn : 4 ≤ n) :
    ((if n = 4 then 3 else (n + 1) / 2 : ℕ) : ℕ∞) ≤ representationNumber (crownGraph n) := by
  apply le_sInf
  rintro _ ⟨k, hk, rfl, w, hw⟩
  exact_mod_cast hl n hn k hk w hw
end OMA.R_wp_bipartite_graph_R1
end
-- STEP wp-bipartite-graph.R1.H1
example : OMA.R_wp_bipartite_graph_R1.H1 := by
  unfold OMA.R_wp_bipartite_graph_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wp-bipartite-graph.R1.H1
-- STEP wp-bipartite-graph.R1.H2
example : OMA.R_wp_bipartite_graph_R1.H2 := by
  unfold OMA.R_wp_bipartite_graph_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wp-bipartite-graph.R1.H2
-- STEP wp-bipartite-graph.R1.H4
example : OMA.R_wp_bipartite_graph_R1.H4 := by
  unfold OMA.R_wp_bipartite_graph_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wp-bipartite-graph.R1.H4
-- END wp-bipartite-graph.R1

-- ANC S wp-gnrs-conjecture
section

/-!
# GNRS conjecture

Source: https://en.wikipedia.org/wiki/GNRS_conjecture
Credit: @sntntHb

The source (Wikipedia) discusses embeddings of the shortest path distances of weighted
undirected graphs into ℓ₁ spaces, real vector spaces in which the distance between two vectors
is the sum of their coordinate differences. It observes that the graphs having an embedding
with at most a given distortion are closed under graph minors, and states the conjecture of
Gupta, Newman, Rabinovich and Sinclair (2004): conversely, every minor-closed family of graphs,
other than the family of all graphs, can be embedded into an ℓ₁ space with bounded distortion.

Formalized proposition. Graphs are finite simple graphs on `Fin n`; a family is a predicate
`F n G`. `H` is a minor of `G` when `G` contains a minor model of `H`: pairwise disjoint,
nonempty, connected branch sets, with a `G`-edge between the branch sets of adjacent vertices
of `H`. A family is minor-closed when it contains every minor of each of its members, and it
is not the family of all graphs when some graph lies outside it. Edge weights are arbitrary
nonnegative reals on the edges of a connected graph, and the distance is the least total weight
of a walk. The target is the sequence space ℓ₁ (Mathlib's `lp` with exponent 1 on `ℕ`).
An embedding has distortion at most `c` when, after scaling by some `r > 0`, every distance is
stretched by a factor between 1 and `c`. The theorem states that for each such family there is
one constant `c` that bounds the distortion for every weighted connected graph in the family.
-/

namespace OMA.S_wp_gnrs_conjecture

/-- `H` is a minor of `G`: there is a minor model of `H` in `G`. -/
def IsMinor {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ B : Fin m → Finset (Fin n),
    (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce ((B i : Finset (Fin n)) : Set (Fin n))).Connected) ∧
    (∀ i j, H.Adj i j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- A family of finite graphs is minor-closed. -/
def MinorClosed (F : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ (m n : ℕ) (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)), F n G → IsMinor H G → F m H

/-- The weighted shortest path distance: the least total weight of a walk from `u` to `v`. -/
noncomputable def weightedDist {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (u v : Fin n) : ℝ :=
  ⨅ p : G.Walk u v, (p.edges.map w).sum

theorem main :
    ∀ F : ∀ n : ℕ, SimpleGraph (Fin n) → Prop, MinorClosed F →
      (∃ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ F n G) →
      ∃ c : ℝ, 1 ≤ c ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), F n G → G.Connected →
          ∀ w : Sym2 (Fin n) → ℝ, (∀ e ∈ G.edgeSet, 0 ≤ w e) →
            ∃ (f : Fin n → lp (fun _ : ℕ => ℝ) 1) (r : ℝ), 0 < r ∧
              ∀ u v : Fin n,
                r * weightedDist G w u v ≤ ‖f u - f v‖ ∧
                ‖f u - f v‖ ≤ c * r * weightedDist G w u v := by
  sorry

end OMA.S_wp_gnrs_conjecture


end

-- BEGIN wp-gnrs-conjecture.R1
section

-- Credit: @Dolcruz
namespace OMA.R_wp_gnrs_conjecture_R1

open OMA.S_wp_gnrs_conjecture

/-- For integer lengths on graphs excluding a fixed clique minor, pack weighted cuts.
    Only adjacent pairs impose upper bounds. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ c : ℝ, 1 ≤ c ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → G.Connected →
    ∀ z : Sym2 (Fin n) → ℕ,
      ∃ (S : Finset ℕ) (cut : ℕ → Fin n → Bool) (a : ℕ → ℝ),
        (∀ i ∈ S, 0 ≤ a i) ∧
        (∀ u v, weightedDist G (fun e => (z e : ℝ)) u v ≤
          ∑ i ∈ S, if cut i u = cut i v then 0 else a i) ∧
        (∀ u v, G.Adj u v →
          (∑ i ∈ S, if cut i u = cut i v then 0 else a i) ≤ c * z s(u,v))

/-- Realize a finite weighted sum of cut distances isometrically in sequence ℓ₁. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ) (cut : ℕ → Fin n → Bool) (a : ℕ → ℝ),
    (∀ i ∈ S, 0 ≤ a i) →
    ∃ f : Fin n → lp (fun _ : ℕ => ℝ) 1, ∀ u v,
      ‖f u - f v‖ = ∑ i ∈ S, if cut i u = cut i v then 0 else a i

lemma integer_scale {E : Type} [Fintype E] (w : E → ℝ) :
    ∃ (r : ℝ) (z : E → ℕ), 0 < r ∧ ∀ e, 0 ≤ w e →
      r * w e ≤ (z e : ℝ) ∧ (z e : ℝ) ≤ 2 * r * w e := by
  classical
  let r := 1 + ∑ e, max 0 (w e)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, fun e => if 0 < w e then ⌊r * w e⌋₊ + 1 else 0, hr, ?_⟩
  intro e hw
  rcases hw.eq_or_lt with he | he
  · simp [← he]
  · simp only [if_pos he, Nat.cast_add, Nat.cast_one]
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => max 0 (w j)⁻¹) (fun j _ => le_max_left _ _) (Finset.mem_univ e)
    have hinv : (w e)⁻¹ ≤ r := by
      dsimp [r]
      linarith [le_max_right 0 (w e)⁻¹]
    have hone : 1 ≤ r * w e := by
      simpa [ne_of_gt he] using mul_le_mul_of_nonneg_right hinv hw
    exact ⟨(Nat.lt_floor_add_one _).le, by
      nlinarith [Nat.floor_le (mul_nonneg hr.le hw)]⟩

lemma walk_cost_le {n : ℕ} {G : SimpleGraph (Fin n)} (w : Sym2 (Fin n) → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {u v : Fin n} (p : G.Walk u v) :
    weightedDist G w u v ≤ (p.edges.map w).sum := by
  apply ciInf_le _ p
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact hw e (q.edges_subset_edgeSet he)

lemma extend_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : Fin n → lp (fun _ : ℕ => ℝ) 1) (w : Sym2 (Fin n) → ℝ) (C : ℝ)
    (h : ∀ u v, G.Adj u v → ‖f u - f v‖ ≤ C * w s(u,v))
    {u v : Fin n} (p : G.Walk u v) : ‖f u - f v‖ ≤ C * (p.edges.map w).sum := by
  induction p with
  | nil => simp
  | @cons u v x huv q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, mul_add]
    have tri := dist_triangle (f u) (f v) (f x)
    simpa only [dist_eq_norm] using tri.trans (by
      simpa only [dist_eq_norm] using add_le_add (h u v huv) ih)
end OMA.R_wp_gnrs_conjecture_R1
end
-- STEP wp-gnrs-conjecture.R1.H2
example : OMA.R_wp_gnrs_conjecture_R1.H2 := by
  unfold OMA.R_wp_gnrs_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wp-gnrs-conjecture.R1.H2
-- END wp-gnrs-conjecture.R1

-- ANC S wp-harborth-s-conjecture
section

/-!
# Harborth's conjecture

Source: https://en.wikipedia.org/wiki/Harborth's_conjecture
Credit: @matejpekar

We use finite simple graphs, as in Geelen, Guo and McKinnon, Conjecture 1.1
(https://doi.org/10.1002/jgt.20304). The planarity predicate follows the arc drawing
in `statements/wp-apex-graph.lean` by @sntntHb, using the Euclidean plane as its target.
-/

namespace OMA.S_wp_harborth_s_conjecture

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A plane drawing has distinct vertices and simple edge arcs whose interiors avoid
all vertices and the interiors of every other edge arc. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → Plane) (arc : G.edgeSet → C(unitInterval, Plane)),
    Function.Injective pos ∧
    (∀ e, Function.Injective (arc e)) ∧
    (∀ e, Sym2.map pos e.1 = s(arc e 0, arc e 1)) ∧
    (∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 → ∀ v, arc e t ≠ pos v) ∧
    (∀ e f, e ≠ f → ∀ s t : unitInterval, (s : ℝ) ∈ Set.Ioo 0 1 → (t : ℝ) ∈ Set.Ioo 0 1 →
      arc e s ≠ arc f t)

/-- In a plane straight-line drawing, edge interiors contain no vertex and are
pairwise disjoint for distinct edges. -/
def IsPlaneStraightLineDrawing {V : Type} (G : SimpleGraph V) (pos : V → Plane) : Prop :=
  Function.Injective pos ∧
    (∀ u v, G.Adj u v → ∀ w, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
    (∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
      Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos x) (pos y)))

/-- Every finite simple planar graph has a plane straight-line drawing with integer edge lengths. -/
theorem main :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsPlanar G →
      ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
        ∀ u v, G.Adj u v → ∃ n : ℕ, dist (pos u) (pos v) = (n : ℝ) := by
  sorry

end OMA.S_wp_harborth_s_conjecture



end

-- BEGIN wp-harborth-s-conjecture.R1
section

-- Reduction wp-harborth-s-conjecture.R1 of Harborth's conjecture
-- Credit: @matejpekar

namespace OMA.R_wp_harborth_s_conjecture_R1

open OMA.S_wp_harborth_s_conjecture
open scoped BigOperators

/-- Fáry's theorem for the graph and drawing definitions in the statement. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsPlanar G →
    ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos

/-- Rational edge lengths for graphs maximal by edge inclusion among those on the
same vertices admitting a plane straight-line drawing. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    (∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos) →
    (∀ H : SimpleGraph V, G ≤ H →
      (∃ pos : V → Plane, IsPlaneStraightLineDrawing H pos) → H = G) →
    ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
      ∀ u v, G.Adj u v → ∃ q : ℚ, dist (pos u) (pos v) = (q : ℝ)

lemma scale_drawing {V : Type} {G : SimpleGraph V} {pos : V → Plane}
    (hpos : IsPlaneStraightLineDrawing G pos) {c : ℝ} (hc : c ≠ 0) :
    IsPlaneStraightLineDrawing G (fun v => c • pos v) := by
  let f : Plane →ᵃ[ℝ] Plane := (c • (LinearMap.id : Plane →ₗ[ℝ] Plane)).toAffineMap
  have hf (x : Plane) : f x = c • x := rfl
  have hinj : Function.Injective f := by
    intro x y hxy
    have h := congrArg (fun z : Plane => c⁻¹ • z) hxy
    simpa only [hf, smul_smul, inv_mul_cancel₀ hc, one_smul] using h
  obtain ⟨hvertices, hinterior, hdisjoint⟩ := hpos
  refine ⟨hinj.comp hvertices, ?_, ?_⟩
  · intro u v huv w hw
    change f (pos w) ∈ openSegment ℝ (f (pos u)) (f (pos v)) at hw
    rw [← image_openSegment] at hw
    obtain ⟨x, hx, heq⟩ := hw
    exact hinterior u v huv w (hinj heq ▸ hx)
  · intro u v x y huv hxy hne
    change Disjoint (openSegment ℝ (f (pos u)) (f (pos v)))
      (openSegment ℝ (f (pos x)) (f (pos y)))
    rw [← image_openSegment, ← image_openSegment]
    exact Set.disjoint_image_of_injective hinj (hdisjoint u v x y huv hxy hne)

lemma rational_to_integral {V : Type} [Finite V] {G : SimpleGraph V} {pos : V → Plane}
    (hpos : IsPlaneStraightLineDrawing G pos)
    (hlength : ∀ u v, G.Adj u v → ∃ q : ℚ, dist (pos u) (pos v) = (q : ℝ)) :
    ∃ pos' : V → Plane, IsPlaneStraightLineDrawing G pos' ∧
      ∀ u v, G.Adj u v → ∃ n : ℕ, dist (pos' u) (pos' v) = (n : ℝ) := by
  classical
  let := Fintype.ofFinite V
  have hall (u v : V) : ∃ q : ℚ, G.Adj u v → dist (pos u) (pos v) = (q : ℝ) := by
    by_cases huv : G.Adj u v
    · obtain ⟨q, hq⟩ := hlength u v huv
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (huv h).elim⟩
  choose q hq using hall
  let d : ℕ := ∏ e : V × V, (q e.1 e.2).den
  have hd : 0 < d := Finset.prod_pos fun e _ => Nat.pos_of_ne_zero (q e.1 e.2).den_nz
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨fun v => (d : ℝ) • pos v, scale_drawing hpos hd'.ne', ?_⟩
  intro u v huv
  obtain ⟨m, hm⟩ : (q u v).den ∣ d :=
    Finset.dvd_prod_of_mem (fun e : V × V => (q e.1 e.2).den) (Finset.mem_univ (u, v))
  let z : ℤ := (q u v).num * (m : ℤ)
  have hdq : (d : ℝ) * (q u v : ℝ) = (z : ℝ) := by
    have hden : ((q u v).den : ℝ) ≠ 0 := by exact_mod_cast (q u v).den_nz
    rw [Rat.cast_def, hm, Nat.cast_mul]
    change (↑(q u v).den * (m : ℝ)) * (↑(q u v).num / ↑(q u v).den) =
      (((q u v).num * (m : ℤ) : ℤ) : ℝ)
    push_cast
    field_simp
  have hdist : dist ((d : ℝ) • pos u) ((d : ℝ) • pos v) = (z : ℝ) := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hd', hq u v huv, hdq]
  have hz : 0 ≤ z := by
    exact_mod_cast (hdist ▸ dist_nonneg : (0 : ℝ) ≤ (z : ℝ))
  exact ⟨z.toNat, hdist.trans (by exact_mod_cast (Int.toNat_of_nonneg hz).symm)⟩
end OMA.R_wp_harborth_s_conjecture_R1
end
-- STEP wp-harborth-s-conjecture.R1.H1
example : OMA.R_wp_harborth_s_conjecture_R1.H1 := by
  unfold OMA.R_wp_harborth_s_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP wp-harborth-s-conjecture.R1.H1
-- END wp-harborth-s-conjecture.R1
