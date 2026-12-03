import Mathlib
import FormalConjectures.ErdosProblems.«101»
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
set_option maxHeartbeats 40000

-- BEGIN Erdos101.erdos_101.R14
section

/-!
# Erdős 101 through 4-cycle supersaturation of four-point lines (`R14`)

A *nondegenerate 4-cycle of four-point lines* in a finite point set `S ⊆ ℝ²` is an ordered
4-tuple `(a, b, c, d)` of four pairwise distinct points of `S` such that all four cyclic sides
`ab`, `bc`, `cd`, `da` belong to `linesWithPointsFor 4 S` and no two consecutive sides coincide.

We split `Erdos101.erdos_101` into:
1. `H1` (Kővári–Sós–Turán / double Cauchy–Schwarz supersaturation): if `S` has at least
   `δ |S|²` four-point lines, then `S` contains at least `c(δ) |S|⁴` nondegenerate 4-cycles of
   four-point lines. (Proof: the collinearity graph of 4-point lines has `6 |L_4(S)| ≥ 6 δ |S|²`
   edges; two applications of Cauchy–Schwarz force `Ω(δ⁴ |S|⁴)` 4-cycles, while degenerate
   tuples with consecutive sides collinear contribute at most `O(|S|³)`.)
2. `H2` (open core at positive 4-uniform density): with no five points collinear, the number of
   nondegenerate 4-cycles of four-point lines is `o(|S|⁴)`.

`H2` follows directly from `Erdos101.erdos_101`, since every nondegenerate 4-cycle determines
two four-point lines `ab` and `cd` with at most `12 * 12 = 144` tuples per pair of lines,
giving at most `144 * |L_4(S)|² = o(|S|⁴)` tuples.
-/

namespace OMA.R_Erdos101_erdos_101_R14

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Double Cauchy–Schwarz supersaturation: quadratically many four-point lines force `Ω(|S|⁴)`
nondegenerate 4-cycles of four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 4 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
        line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
        line[ℝ, d, a] ≠ line[ℝ, a, b])).card : ℝ)

/-- Open core: with no five collinear points, the nondegenerate 4-cycles of four-point lines
have vanishing density `o(|S|⁴)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
      line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
      line[ℝ, d, a] ≠ line[ℝ, a, b])).card : ℝ) < c * (S.card : ℝ) ^ 4
end OMA.R_Erdos101_erdos_101_R14
end
-- STEP Erdos101.erdos_101.R14.H1
example : OMA.R_Erdos101_erdos_101_R14.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R14.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R14.H1
-- END Erdos101.erdos_101.R14

-- BEGIN Erdos101.erdos_101.R15
section

/-!
# Erdős 101 through nondegenerate 2-path (V-triple) supersaturation (`R15`)

A *nondegenerate 2-path (V-triple) of four-point lines* in a finite point set `S ⊆ ℝ²` is an
ordered triple `(a, b, c)` of pairwise distinct points of `S` such that both `line[ℝ, a, b]`
and `line[ℝ, b, c]` belong to `linesWithPointsFor 4 S` and `line[ℝ, a, b] ≠ line[ℝ, b, c]`.

We split `Erdos101.erdos_101` into:
1. `H1` (Cauchy–Schwarz supersaturation): if `S` has at least `δ |S|²` four-point lines, then
   `S` contains at least `c(δ) |S|³` nondegenerate 2-paths of four-point lines.
2. `H2` (open core at positive 3-uniform density): with no five collinear points, the number of
   nondegenerate 2-paths of four-point lines is `o(|S|³)`.

`H2` follows directly from `Erdos101.erdos_101`, since every nondegenerate 2-path `(a, b, c)`
determines a four-point line `ab` (at most `12` choices of `(a, b)` per line) together with a
point `c ∈ S`, giving at most `12 |S| |L_4(S)| = o(|S|³)` triples.
-/

namespace OMA.R_Erdos101_erdos_101_R15

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Cauchy–Schwarz supersaturation: quadratically many four-point lines force `Ω(|S|³)`
nondegenerate 2-paths (V-triples) of four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 3 ≤
      (((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
        let (a, b, c') := t
        a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'])).card : ℝ)

/-- Open core: with no five collinear points, the nondegenerate 2-paths of four-point lines
have vanishing density `o(|S|³)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
      let (a, b, c') := t
      a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'])).card : ℝ) < c * (S.card : ℝ) ^ 3
end OMA.R_Erdos101_erdos_101_R15
end
-- STEP Erdos101.erdos_101.R15.H1
example : OMA.R_Erdos101_erdos_101_R15.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R15.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R15.H1
-- END Erdos101.erdos_101.R15

-- BEGIN Erdos101.erdos_101.R16
section

/-!
# Erdős 101 through 3-pencil (concurrent triple of four-point lines) supersaturation (`R16`)

A *rich 3-star* in a finite point set `S ⊆ ℝ²` is an ordered 4-tuple `(b, a₁, a₂, a₃)` of
points of `S` such that `a₁, a₂, a₃` each differ from `b` and lie on three pairwise distinct
four-point lines of `S` passing through `b`.

We split `Erdos101.erdos_101` into:
1. `H1` (cubic Jensen / Hölder supersaturation): if `S` has at least `δ |S|²` four-point lines,
   then `S` contains at least `c(δ) |S|⁴` rich 3-stars.
2. `H2` (open core at positive 4-uniform density): with no five collinear points, the number of
   rich 3-stars is `o(|S|⁴)`.

`H2` follows directly from `Erdos101.erdos_101`, since every rich 3-star `(b, a₁, a₂, a₃)`
determines a four-point line `a₁b` (`≤ 12` choices of `(b, a₁)`) together with `(a₂, a₃) ∈ S²`,
giving at most `12 |S|² |L_4(S)| = o(|S|⁴)` tuples.
-/

namespace OMA.R_Erdos101_erdos_101_R16

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Cubic Hölder supersaturation: quadratically many four-point lines force `Ω(|S|⁴)` rich
3-stars (concurrent triples of distinct four-point lines through a common point). -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 4 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
        line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a3, b])).card : ℝ)

/-- Open core: with no five collinear points, the rich 3-stars of four-point lines have
vanishing density `o(|S|⁴)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b])).card : ℝ) < c * (S.card : ℝ) ^ 4
end OMA.R_Erdos101_erdos_101_R16
end
-- STEP Erdos101.erdos_101.R16.H1
example : OMA.R_Erdos101_erdos_101_R16.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R16.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R16.H1
-- END Erdos101.erdos_101.R16

-- BEGIN Erdos101.erdos_101.R17
section

/-!
# Erdős 101 through 4-pencil (concurrent quadruple of four-point lines) supersaturation (`R17`)

A *rich 4-star* in a finite point set `S ⊆ ℝ²` is an ordered 5-tuple `(b, a₁, a₂, a₃, a₄)` of
points of `S` such that `a₁, a₂, a₃, a₄` each differ from `b` and lie on four pairwise distinct
four-point lines of `S` passing through `b`.

We split `Erdos101.erdos_101` into:
1. `H1` (quartic Cauchy–Schwarz supersaturation): if `S` has at least `δ |S|²` four-point lines,
   then `S` contains at least `c(δ) |S|⁵` rich 4-stars.
2. `H2` (open core at positive 5-uniform density): with no five collinear points, the number of
   rich 4-stars is `o(|S|⁵)`.

`H2` follows directly from `Erdos101.erdos_101`, since every rich 4-star determines a four-point
line `a₁b` (`≤ 12` choices of `(b, a₁)`) together with `(a₂, a₃, a₄) ∈ S³`, giving at most
`12 |S|³ |L_4(S)| = o(|S|⁵)` tuples.
-/

namespace OMA.R_Erdos101_erdos_101_R17

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Quartic Cauchy–Schwarz supersaturation: quadratically many four-point lines force `Ω(|S|⁵)`
rich 4-stars (concurrent quadruples of distinct four-point lines through a common point). -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 5 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3, a4) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
        line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card : ℝ)

/-- Open core: with no five collinear points, the rich 4-stars of four-point lines have
vanishing density `o(|S|⁵)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3, a4) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card : ℝ) < c * (S.card : ℝ) ^ 5
end OMA.R_Erdos101_erdos_101_R17
end
-- STEP Erdos101.erdos_101.R17.H1
example : OMA.R_Erdos101_erdos_101_R17.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R17.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R17.H1
-- END Erdos101.erdos_101.R17

-- BEGIN Erdos101.erdos_101.R18
section

/-!
# Erdős 101 through nondegenerate 3-path supersaturation via minimum-degree core (`R18`)

A *nondegenerate 3-path of four-point lines* in a finite point set `S ⊆ ℝ²` is an ordered
4-tuple `(a, b, c, d)` of points of `S` such that `a ≠ b`, `b ≠ c`, `c ≠ d`, all three lines
`ab`, `bc`, `cd` belong to `linesWithPointsFor 4 S`, and consecutive lines are distinct
(`line[ℝ, a, b] ≠ line[ℝ, b, c]` and `line[ℝ, b, c] ≠ line[ℝ, c, d]`).

We split `Erdos101.erdos_101` into:
1. `H1` (minimum-degree pruning + 3-path supersaturation): if `S` has at least `δ |S|²`
   four-point lines, then iteratively pruning vertices of degree `< 3 δ |S|` leaves a nonempty
   induced subgraph with `≥ 6 δ |S|²` directed edges and minimum degree `≥ 3 δ |S|`, forcing
   at least `c(δ) |S|⁴` nondegenerate 3-paths of four-point lines.
2. `H2` (open core at positive 4-uniform density): with no five collinear points, the number of
   nondegenerate 3-paths of four-point lines is `o(|S|⁴)`.

`H2` follows directly from `Erdos101.erdos_101`, since every nondegenerate 3-path determines a
four-point line `ab` (`≤ 12` choices of `(a, b)`) together with `(c, d) ∈ S²`, giving at most
`12 |S|² |L_4(S)| = o(|S|⁴)` tuples.
-/

namespace OMA.R_Erdos101_erdos_101_R18

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Minimum-degree core supersaturation: quadratically many four-point lines force `Ω(|S|⁴)`
nondegenerate 3-paths of four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 4 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ)

/-- Open core: with no five collinear points, the nondegenerate 3-paths of four-point lines
have vanishing density `o(|S|⁴)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ) < c * (S.card : ℝ) ^ 4
end OMA.R_Erdos101_erdos_101_R18
end
-- STEP Erdos101.erdos_101.R18.H1
example : OMA.R_Erdos101_erdos_101_R18.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R18.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R18.H1
-- END Erdos101.erdos_101.R18

-- BEGIN Erdos101.erdos_101.R19
section

-- Reduction Erdos101.erdos_101.R19 of Erdős Problem 101
-- Credit: @Hankyone

/-!
# Erdős 101 through triangle removal: count triangles whose three sides are four-point lines

Call a triple `{x, y, z}` of points of `S` a *rich triangle* when it is not collinear and each of
the three lines `xy`, `yz`, `zx` contains exactly four points of `S`.

* `H1` (a lemma, by the triangle removal lemma): four-point lines are supersaturated. If `S` has at
  least `δ |S|²` four-point lines, then it has at least `c(δ) |S|³` rich triangles. Join two points
  of `S` when they lie on a common four-point line. Two distinct four-point lines share at most one
  point, so the lines give `δ |S|²` edge-disjoint triangles and the graph is `δ`-far from
  triangle-free. Triangle removal then gives `c |S|³` triangles, and at most four of them per line
  are collinear, which is `O(|S|²)` in total. No hypothesis on five collinear points is needed.
* `H2` (the remaining core): in a large set with no five collinear points the rich triangles are a
  vanishing fraction of all triples.

The gain over the problem itself. The target bounds a family of lines that is sparse as a
hypergraph (at most `|S|²` quadruples among `|S|⁴`), where no density argument applies. `H2` asks
the same question at positive density: a counterexample is a 3-uniform hypergraph of rich
triangles with `c |S|³` edges on the points of `S`, so that every dense-hypergraph tool applies to
it (for instance it contains complete tripartite pieces of any fixed size: three groups of `t`
points with all `3 t²` connecting lines four-point lines). `H2` follows from the problem at once,
since a rich triangle is a four-point line together with one more point; so nothing is lost.
-/

namespace OMA.R_Erdos101_erdos_101_R19

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Supersaturation: quadratically many four-point lines force cubically many triangles all of
whose sides are four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 3 ≤ (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)

/-- The core at positive density: with no five points on a line, the triangles all of whose sides
are four-point lines are `o(|S|³)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) <
      c * (S.card : ℝ) ^ 3
end OMA.R_Erdos101_erdos_101_R19
end
-- STEP Erdos101.erdos_101.R19.H1
example : OMA.R_Erdos101_erdos_101_R19.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R19.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R19.H1
-- END Erdos101.erdos_101.R19

-- BEGIN Erdos101.erdos_101.R19.H2.R2
section

-- Reduction Erdos101.erdos_101.R19.H2.R2 of step Erdos101.erdos_101.R19.H2
-- Credit: @Oceanswave

/-!
# Tripartite Rainbow Focal-Star Reduction for Rich Four-Point Triangles (`R19.H2.R2`)

Reduces `OMA.R_Erdos101_erdos_101_R19.H2` (subcubic sparsity of non-collinear triangles whose
three sides are four-point lines) to a focal-star incidence configuration:

1. `H1`: Any 3-uniform hypergraph `T ⊆ S.powersetCard 3` on a nonempty finite set `S ⊆ ℝ²` with
   `c * |S|^3 ≤ |T|` admits pairwise disjoint subsets `V1, V2, V3 ⊆ S` and a focal vertex
   `p₀ ∈ V1` belonging to at least `(2 * c / 9) * |S|^2` rainbow triples `{p₀, y, z} ∈ T` with
   `(y, z) ∈ V2 × V3`.
2. `H2`: When `E ⊆ V2 × V3` consists of `≥ η * |S|^2` pairs forming non-collinear rich triangles
   with `p₀`, four-point line occupancy forces at least `(η / 3) * |S|` distinct four-point lines
   through `p₀` and at least `(η / 12) * |S|^2` distinct transversal four-point lines `line[ℝ, y, z]`
   avoiding `p₀`.
3. `H3`: Sparsity of such focal-star rich-triangle configurations in five-free point sets.
-/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Tripartite rainbow and focal-vertex link extraction for dense 3-uniform hypergraphs. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ S : Finset ℝ², 0 < S.card → ∀ T : Finset (Finset ℝ²),
    T ⊆ S.powersetCard 3 → c * (S.card : ℝ) ^ 3 ≤ (T.card : ℝ) →
    ∃ V1 V2 V3 : Finset ℝ²,
      V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ p₀ ∈ V1,
        (2 * c / 9) * (S.card : ℝ) ^ 2 ≤
          (((V2 ×ˢ V3).filter (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card : ℝ)

/-- Four-point star degree and transversal four-point line density from a dense focal link `E`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ S V2 V3 : Finset ℝ², V2 ⊆ S → V3 ⊆ S →
    ∀ p₀ ∈ S, p₀ ∉ V2 → p₀ ∉ V3 → Disjoint V2 V3 →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ V2 ×ˢ V3 → η * (S.card : ℝ) ^ 2 ≤ (E.card : ℝ) →
      (∀ yz ∈ E, ¬ Collinear ℝ ({p₀, yz.1, yz.2} : Set ℝ²) ∧
        line[ℝ, p₀, yz.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p₀, yz.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, yz.1, yz.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (η / 3) * (S.card : ℝ) ≤ ((E.image (fun yz => line[ℝ, p₀, yz.1])).card : ℝ) ∧
      (η / 12) * (S.card : ℝ) ^ 2 ≤ ((E.image (fun yz => line[ℝ, yz.1, yz.2])).card : ℝ)

/-- Sparsity of focal-star rich-triangle configurations with linear star degree and quadratic
transversal four-point line count. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ V2 V3 : Finset ℝ², V2 ⊆ S → V3 ⊆ S →
    ∀ p₀ ∈ S, p₀ ∉ V2 → p₀ ∉ V3 → Disjoint V2 V3 →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ V2 ×ˢ V3 →
      (∀ yz ∈ E, ¬ Collinear ℝ ({p₀, yz.1, yz.2} : Set ℝ²) ∧
        line[ℝ, p₀, yz.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p₀, yz.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, yz.1, yz.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (η / 3) * (S.card : ℝ) ≤ ((E.image (fun yz => line[ℝ, p₀, yz.1])).card : ℝ) →
      (η / 12) * (S.card : ℝ) ^ 2 ≤ ((E.image (fun yz => line[ℝ, yz.1, yz.2])).card : ℝ) →
      (E.card : ℝ) < η * (S.card : ℝ) ^ 2
end OMA.R_Erdos101_erdos_101_R19_H2_R2
end
-- STEP Erdos101.erdos_101.R19.H2.R2.H1
example : OMA.R_Erdos101_erdos_101_R19_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R19_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R19.H2.R2.H1
-- STEP Erdos101.erdos_101.R19.H2.R2.H2
example : OMA.R_Erdos101_erdos_101_R19_H2_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R19_H2_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R19.H2.R2.H2
-- END Erdos101.erdos_101.R19.H2.R2

-- BEGIN Erdos101.erdos_101.R19.H2.R2.H3.R1
section

/-!
# Three pencils and a grid of bounded row and column sizes

Averaging in the focal link supplies two more centers off a common line with
the original center. In a chart sending these two centers to infinity, each
marked point lies in a three-point row and a three-point column. The original
center stays finite, so both ends of every retained link edge still lie on
four-point lines through the origin.
-/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1

open EuclideanGeometry
open scoped Classical

/-- A dense incidence relation has two compatible left vertices sharing linearly
many right vertices of linear degree. One can discard low-degree right vertices,
then count ordered pairs of neighbors, excluding at most four partners per vertex. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ (X : Type) [DecidableEq X] (S A B : Finset X), N ≤ S.card → A ⊆ S → B ⊆ S →
    ∀ F : X → Finset X, (∀ a ∈ A, (F a).card ≤ 4) →
    ∀ E : Finset (X × X), E ⊆ A ×ˢ B → η * (S.card : ℝ)^2 ≤ E.card →
    ∃ a ∈ A, ∃ b ∈ A, b ∉ F a ∧ ∃ Q ⊆ B, κ * S.card ≤ Q.card ∧
      ∀ z ∈ Q, (a,z) ∈ E ∧ (b,z) ∈ E ∧
        κ * S.card ≤ ((A.filter (fun y => (y,z) ∈ E)).card : ℝ)

/-- Use the line through a and b as the line at infinity, their two pencils as
coordinate directions, and p as origin. At most four points leave the chart.
For a surviving point, only the lines through a deleted point can lose partners.
At most twenty sites are deleted or lie on damaged lines through p. For a
surviving marked point at most sixteen further partners lie on damaged joins. -/
def H2 : Prop :=
  ∀ (S Q : Finset ℝ²) (p a b : ℝ²) (d : ℝ), NonCollinearFor 5 (S : Set ℝ²) →
    p ∈ S → a ∈ S → b ∈ S → p ≠ a → b ∉ line[ℝ,p,a] → Q ⊆ S →
    (∀ z ∈ Q, line[ℝ,p,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ,a,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ,b,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      d ≤ ((S.filter (fun y => line[ℝ,p,y] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ,y,z] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)) →
    ∃ T R : Finset ℝ², R ⊆ T ∧ T.card ≤ S.card ∧ S.card ≤ T.card + 4 ∧
      Q.card ≤ R.card + 20 ∧ (0 : ℝ²) ∈ T ∧ NonCollinearFor 5 (T : Set ℝ²) ∧
      (∀ (i : Fin 2) (u : ℝ), (T.filter (fun x => x i = u)).card ≤ 3) ∧
      ∀ z ∈ R, (∀ i : Fin 2, (T.filter (fun x => x i = z i)).card = 3) ∧
        line[ℝ,(0 : ℝ²),z] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        d ≤ ((T.filter (fun y => line[ℝ,(0 : ℝ²),y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          line[ℝ,y,z] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ) + 36

/-- The remaining grid incidence estimate. Both coordinate fibers have size at
most three. Count the high-degree points at the intersection of a full row,
a full column, and a four-point line through the origin. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card → (0 : ℝ²) ∈ T →
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ (i : Fin 2) (u : ℝ), (T.filter (fun x => x i = u)).card ≤ 3) →
    ∀ R ⊆ T, (∀ z ∈ R, (∀ i : Fin 2, (T.filter (fun x => x i = z i)).card = 3) ∧
      line[ℝ,(0 : ℝ²),z] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ε * T.card ≤ ((T.filter (fun y => line[ℝ,(0 : ℝ²),y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          line[ℝ,y,z] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ)) →
      (R.card : ℝ) < ε * T.card

private lemma line_cap (S : Finset ℝ²) (h5 : NonCollinearFor 5 (S : Set ℝ²)) (p a : ℝ²) :
    (S.filter (fun x => x ∈ line[ℝ,p,a])).card ≤ 4 := by
  by_contra! large
  obtain ⟨U, sub, five⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from large)
  apply h5 (U : Set ℝ²) (Finset.coe_subset.mpr (sub.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨p, a -ᵥ p, ?_⟩
  intro x hx
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (sub hx)).2
  exact ⟨u, hu.symm⟩
end OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1
end
-- STEP Erdos101.erdos_101.R19.H2.R2.H3.R1.H1
example : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R19.H2.R2.H3.R1.H1
-- END Erdos101.erdos_101.R19.H2.R2.H3.R1

-- BEGIN Erdos101.erdos_101.R19.H2.R2.H3.R2
section

namespace OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2

open EuclideanGeometry
open scoped Classical

/- Choose a projective line at infinity through p avoiding the other points of S.
Send p to the vertical point at infinity. Each rich spoke then leaves a column
of three points, while every selected transversal becomes a graph y = ax + b.
Its four points have distinct first coordinates. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²), p ∈ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ S ×ˢ S →
      (∀ e ∈ E, ¬ Collinear ℝ ({p, e.1, e.2} : Set ℝ²) ∧
        line[ℝ, p, e.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ T L : Finset (ℝ × ℝ), T.card + 1 = S.card ∧
        L.card = (E.image (fun e => line[ℝ, e.1, e.2])).card ∧
        (∀ x : ℝ, (T.filter (fun q => q.1 = x)).card ≤ 3) ∧
        (∀ a b : ℝ, (T.filter (fun q => q.2 = a * q.1 + b)).card ≤ 4) ∧
        ∀ l ∈ L, (T.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4 ∧
          2 ≤ (T.filter (fun q => q.2 = l.1 * q.1 + l.2 ∧
            (T.filter (fun r => r.1 = q.1)).card = 3)).card

/- In coordinates the incidence estimate concerns affine functions attaining
four prescribed set-valued samples, at least two in columns of size three. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ T L : Finset (ℝ × ℝ), M ≤ T.card →
    (∀ x : ℝ, (T.filter (fun q => q.1 = x)).card ≤ 3) →
    (∀ a b : ℝ, (T.filter (fun q => q.2 = a * q.1 + b)).card ≤ 4) →
    (∀ l ∈ L, (T.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4 ∧
      2 ≤ (T.filter (fun q => q.2 = l.1 * q.1 + l.2 ∧
        (T.filter (fun r => r.1 = q.1)).card = 3)).card) →
    (L.card : ℝ) < δ * (T.card : ℝ) ^ 2
end OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2
end
-- STEP Erdos101.erdos_101.R19.H2.R2.H3.R2.H1
example : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R19.H2.R2.H3.R2.H1
-- END Erdos101.erdos_101.R19.H2.R2.H3.R2

-- BEGIN Erdos101.erdos_101.R2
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
-- STEP Erdos101.erdos_101.R2.H2
example : OMA.R_Erdos101_erdos_101_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H2
-- END Erdos101.erdos_101.R2

-- BEGIN Erdos101.erdos_101.R2.H1.R1
section

-- Reduction Erdos101.erdos_101.R2.H1.R1 of step Erdos101.erdos_101.R2.H1
-- Credit: @ubuwaits

/-!
# Center-dependent division ratios on homogeneous representatives

The geometric extraction asks for one nonzero representative of each plane
point and one division ratio for each starting point of a marked triple.
The second step is a finite inverse theorem about these representatives. A
dense family with center-dependent ratios contains a dense constant-ratio
subfamily. On this subfamily the vertex factors cancel around every triangle.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Geometric extraction of compatible representatives on four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ*(S.card : ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ ρ*(S.card : ℝ)^2 ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
        let X (x : S) : ℝ × ℝ² := ((h x : ℝ), (h x : ℝ) • (x : ℝ²))
        ∀ e ∈ T, X e.2.2 = (1-(s e.1 : ℝ)) • X e.1 + (s e.1 : ℝ) • X e.2.1

/-- A positive proportion of a dense family of marked triples with one
division ratio per starting point share a single division ratio. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → ∀ T : Finset (S × S × S),
    ExplicitDisjoint T → ρ*(S.card : ℝ)^2 ≤ T.card →
    ∀ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) →
    (let X (x : S) : ℝ × ℝ² := ((h x : ℝ), (h x : ℝ) • (x : ℝ²))
     ∀ e ∈ T, X e.2.2 = (1-(s e.1 : ℝ)) • X e.1 + (s e.1 : ℝ) • X e.2.1) →
    ∃ r : ℝˣ, r ≠ 1 ∧ ∃ U ⊆ T, η*(S.card : ℝ)^2 ≤ U.card ∧ ∀ e ∈ U, s e.1 = r
end OMA.R_Erdos101_erdos_101_R2_H1_R1
end
-- STEP Erdos101.erdos_101.R2.H1.R1.H2
example : OMA.R_Erdos101_erdos_101_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R1.H2
-- END Erdos101.erdos_101.R2.H1.R1

-- BEGIN Erdos101.erdos_101.R2.H1.R1.H1.R1
section

/-!
# Two cycle conditions for lifting marked triples

Write z = ax + by, a+b=1. The z-to-x graph carries the gain a and
the x-to-y graph carries b/a. Balance means that the signed product
along every closed walk is one. The two graphs can be integrated
independently. A single rescaling in the second graph then makes the
two potentials compatible at every center.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- In the graph of pairs (vertex, accumulated gain), two paths from a
component root to a fixed vertex must have the same final gain. This
gives a potential, including on components with no distinguished vertex. -/
theorem potential (E : ℝ² → ℝ² → ℝˣ → Prop)
    (bal : ∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
      E p.1 q.1 (q.2 / p.2)) (x,i) (x,j) → i = j) :
    ∃ f : ℝ² → ℝˣ, ∀ x y g, E x y g → f y = f x * g := by
  classical
  let R (p q : ℝ² × ℝˣ) := E p.1 q.1 (q.2 / p.2)
  have step {x y g} (he : E x y g) (t : ℝˣ) : Relation.EqvGen R (x,t) (y,t*g) := by
    apply Relation.EqvGen.rel
    simpa [R] using he
  let C (v : ℝ²) : Set ℝ² := {u | ∃ g, Relation.EqvGen R (u,1) (v,g)}
  have nonemptyC v : (C v).Nonempty := ⟨v,1,.refl _⟩
  let pick (s : Set ℝ²) := if h : s.Nonempty then h.choose else 0
  have path v : ∃ g, Relation.EqvGen R (pick (C v),1) (v,g) := by
    change pick (C v) ∈ C v
    simpa only [pick,dif_pos (nonemptyC v)] using (nonemptyC v).choose_spec
  refine ⟨fun v => (path v).choose,?_⟩
  intro x y g he
  have same : C x = C y := by
    ext u
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨_,.trans _ _ _ hk (step he k)⟩
    · rintro ⟨k,hk⟩
      have back : Relation.EqvGen R (x,k/g) (y,k) := by simpa using step he (k/g)
      exact ⟨_,.trans _ _ _ hk (.symm _ _ back)⟩
  have hy : Relation.EqvGen R (pick (C x),1) (y,(path y).choose) :=
    (congrArg (fun r => Relation.EqvGen R (r,1) (y,(path y).choose))
      (congrArg pick same)).mpr (path y).choose_spec
  exact bal y _ _ (.trans _ _ _ (.symm _ _ hy)
    (.trans _ _ _ (path x).choose_spec (step he _)))

/-- Extract triples with balanced products of the first barycentric coefficient. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ*(S.card : ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ T : Finset (S × S × S), ∃ a b : (S × S × S) → ℝˣ, (ExplicitDisjoint T ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) ∧
      ρ*(S.card : ℝ)^2 ≤ T.card ∧ (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
        (x,i) (x,j) → i = j)

/-- On a dense first-balanced family, find a dense subsystem on which
the affine odds b/a have trivial products around center-to-endpoint cycles. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ), (ExplicitDisjoint T ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
    ρ*(S.card : ℝ)^2 ≤ T.card → (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
        (x,i) (x,j) → i = j) →
    ∃ U ⊆ T, η*(S.card : ℝ)^2 ≤ U.card ∧ (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ U, (e.1 : ℝ²) = p.1 ∧ (e.2.1 : ℝ²) = q.1 ∧ b e / a e = q.2 / p.2)
        (x,i) (x,j) → i = j)
end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1
end
-- STEP Erdos101.erdos_101.R2.H1.R1.H1.R1.H2
example : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos101.erdos_101.R2.H1.R1.H1.R1.H2
-- END Erdos101.erdos_101.R2.H1.R1.H1.R1
