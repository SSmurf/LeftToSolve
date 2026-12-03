import Mathlib
import FormalConjectures.Mathoverflow.«34145»
import FormalConjectures.Mathoverflow.«75792»
import FormalConjectures.Paper.ManickamMiklosSinghiConjecture
import FormalConjectures.Wikipedia.LittlewoodConjecture
import FormalConjectures.Wikipedia.LovaszConjecture
import FormalConjectures.Wikipedia.LovaszPlummerConjecture
import FormalConjectures.Wikipedia.LychrelNumbers
import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib.Tactic
set_option maxHeartbeats 40000

-- BEGIN LittlewoodConjecture.padic_littlewood_conjecture.R1
section

-- Reduction LittlewoodConjecture.padic_littlewood_conjecture.R1 of the p-adic Littlewood conjecture
-- (liminf formulation)
-- Credit: @marcusbuffett

/-!
# The p-adic Littlewood conjecture (liminf form) is only open for badly approximable numbers

The conjecture says `liminf n * |n|_p * ‖nα‖ = 0` for every real `α` and prime `p`, where `‖x‖`
is the distance to the nearest integer.

* `H1` (classical remark): if `n ‖nα‖` is arbitrarily small for infinitely many `n` (`α` is not
  badly approximable), the liminf is `0`, because `|n|_p ≤ 1` and all terms are nonnegative.
* `H2`: the conjecture when `n ‖nα‖ ≥ ε` for all large `n` (`α` badly approximable). This is
  the open part.
-/

namespace OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1

open Filter

/-- The case of an `α` that is not badly approximable. -/
def H1 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime →
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, n * distToNearestInt (n * α) < ε) →
    atTop.liminf (fun (n : ℕ) ↦ n * padicNorm p n * distToNearestInt (n * α)) = 0

/-- The open part: badly approximable `α`. -/
def H2 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime →
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ n * distToNearestInt (n * α)) →
    atTop.liminf (fun (n : ℕ) ↦ n * padicNorm p n * distToNearestInt (n * α)) = 0
end OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1
end
-- STEP LittlewoodConjecture.padic_littlewood_conjecture.R1.H1
example : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1.H1 := by
  unfold OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LittlewoodConjecture.padic_littlewood_conjecture.R1.H1
-- END LittlewoodConjecture.padic_littlewood_conjecture.R1

-- BEGIN LovaszConjecture.lovasz_conjecture.variants.dense.R1
section

/-! The Hamiltonian path corollary from the Hamiltonian cycle theorem. Christofides, Hladký
and Máthé, Hamilton cycles in dense vertex-transitive graphs, J. Combin. Theory Ser. B 109
(2014), Theorem 2: for every ε > 0 there is n₀ such that every connected vertex-transitive
graph on n ≥ n₀ vertices with degree at least ε n has a Hamiltonian cycle. Removing the
first edge of a Hamiltonian cycle leaves a Hamiltonian path. -/

namespace OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1
open SimpleGraph

/-- The Hamiltonian cycle theorem of Christofides, Hladký and Máthé. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
    G.Connected → LovaszConjecture.IsVertexTransitive G → ε * Fintype.card V ≤ G.minDegree →
    ∃ (v : V) (c : G.Walk v v), c.IsHamiltonianCycle

/-- A graph with a Hamiltonian cycle has a Hamiltonian path. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    (c : G.Walk v v), c.IsHamiltonianCycle → LovaszConjecture.HasHamiltonianPath G
end OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1
end
-- STEP LovaszConjecture.lovasz_conjecture.variants.dense.R1.H2
example : OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1.H2 := by
  unfold OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LovaszConjecture.lovasz_conjecture.variants.dense.R1.H2
-- END LovaszConjecture.lovasz_conjecture.variants.dense.R1

-- BEGIN LovaszPlummerConjecture.sheehan_conjecture.R1
section

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1

open SimpleGraph LovaszPlummerConjecture

/-- The second-cycle conclusion of Thomason's parity argument when both
endpoints of the chosen initial edge may have even degree. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
      ∀ (e : Sym2 V), e ∈ c.edges →
        (∀ u, G.degree u % 2 ≠ 1 → u ∈ e) →
        ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
          c'.edges.toFinset ≠ c.edges.toFinset

open scoped Classical in
/-- The remaining cases have no matching of unused edges whose uncovered
vertices all lie on a single edge of the given Hamiltonian cycle. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
      (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ c.edges ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
      ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
        c'.edges.toFinset ≠ c.edges.toFinset
end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1
end
-- STEP LovaszPlummerConjecture.sheehan_conjecture.R1.H1
example : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1.H1 := by
  unfold OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LovaszPlummerConjecture.sheehan_conjecture.R1.H1
-- END LovaszPlummerConjecture.sheehan_conjecture.R1

-- BEGIN LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1
section

/-! Split the unmatched-chord case using a dominated boundary on the given cycle. -/

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1

open SimpleGraph LovaszPlummerConjecture

/-- The rotation lemma with domination required only at cycle-neighbors of I. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
    ∀ I : Finset V, I.Nonempty →
      (∀ x ∈ I, ∀ y ∈ I, s(x,y) ∉ c.edges) →
      (∀ u : V, u ∉ I → (∃ x ∈ I, s(u,x) ∈ c.edges) →
        ∃ w ∈ I, G.Adj u w ∧ s(u,w) ∉ c.edges) →
      ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧
        d.edges.toFinset ≠ c.edges.toFinset

open scoped Classical in
/-- The residual quartic case in which neither a removable chord matching
nor a nonempty cycle-independent set with dominated cycle-boundary exists. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hreg : ∀ u, G.degree u = 4) (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V), M ≤ G ∧ e ∈ c.edges ∧
      (∀ u, M.degree u ≤ 1) ∧ (∀ u, M.degree u = 0 → u ∈ e) ∧
      (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
    (¬ ∃ I : Finset V, I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, s(x,y) ∉ c.edges) ∧
      (∀ u : V, u ∉ I → (∃ x ∈ I, s(u,x) ∈ c.edges) →
        ∃ w ∈ I, G.Adj u w ∧ s(u,w) ∉ c.edges)) →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset
end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1
end
-- STEP LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H1
example : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H1
-- END LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1

-- ANC R LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R1
section

/-! A two-step rotation of the marked rim reduces the even case to two
chord orbits. In the remaining case a specified edge has an absent translate.
The indexing lemma is adapted from open-math-agents PR 5313. -/
namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1
open SimpleGraph Finset LovaszPlummerConjecture

private lemma cycle_indexing {V : Type} [Fintype V] [DecidableEq V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) (v : V) (c : G.Walk v v)
    (hc : LovaszPlummerConjecture.IsHamiltonianCycle G c) :
    3 ≤ Fintype.card V ∧
    ∃ (e : Fin (Fintype.card V) ≃ V),
      (∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1))) ∧
      (∀ x y : V, s(x, y) ∈ c.edges ↔
        ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1))) := by
  have hcyc : c.IsCycle := hc.1
  have hham : ∀ w, w ∈ c.support := hc.2
  have h3 : 3 ≤ c.length := hcyc.three_le_length
  have hnodup : c.support.dropLast.Nodup := hcyc.nodup_dropLast_support
  have hlen_sup : c.support.length = c.length + 1 := Walk.length_support c
  have hlen_dl : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, hlen_sup]; omega
  have hmem_dl : ∀ w : V, w ∈ c.support.dropLast := by
    intro w
    have hw := hham w
    have hne : c.support ≠ [] := Walk.support_ne_nil c
    have hsplit : c.support = c.support.dropLast ++ [c.support.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hw
    · have hlast : c.support.getLast hne = v := Walk.getLast_support c
      have hpos : 0 < c.support.dropLast.length := by rw [hlen_dl]; omega
      have h0 : c.support.dropLast[0] = v := by
        rw [List.getElem_dropLast (by omega), ← List.head_eq_getElem_zero hne, Walk.head_support c]
      have hmem : v ∈ c.support.dropLast :=
        Eq.subst (motive := fun x => x ∈ c.support.dropLast) h0 (List.getElem_mem hpos)
      rw [hlast]
      exact hmem
  have hcard : c.length = Fintype.card V := by
    have h1 : c.support.dropLast.toFinset = Finset.univ := by
      ext w; simp [hmem_dl w]
    have h2 := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ, hlen_dl] at h2
    exact h2
  have hn3 : 3 ≤ Fintype.card V := hcard ▸ h3
  have hbij : Function.Bijective (fun i : Fin (Fintype.card V) =>
      c.support.dropLast[i.val]'(by rw [hlen_dl, hcard]; exact i.isLt)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => ?_, by simp⟩
    exact Fin.ext (hnodup.getElem_inj_iff.mp hij)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective _ hbij
  have he_def : ∀ i : Fin (Fintype.card V),
      e i = c.support.dropLast[i.val]'(by rw [hlen_dl, hcard]; exact i.isLt) :=
    fun _ => rfl
  have hgetVert_eq : ∀ i : ℕ, (hi : i < Fintype.card V) →
      c.getVert i = e ⟨i, hi⟩ := by
    intro i hi
    rw [he_def, Walk.getVert_eq_support_getElem c (by rw [hcard]; omega),
      List.getElem_dropLast]
  have hlast_eq : c.getVert (Fintype.card V) = e ⟨0, by omega⟩ := by
    calc
      c.getVert (Fintype.card V) = c.getVert c.length := by rw [hcard]
      _ = v := Walk.getVert_length c
      _ = c.support.head (Walk.support_ne_nil c) := (Walk.head_support c).symm
      _ = c.support[0]'(by rw [hlen_sup]; omega) := List.head_eq_getElem_zero _
      _ = c.support.dropLast[0]'(by rw [hlen_dl]; omega) := (List.getElem_dropLast _).symm
      _ = e ⟨0, by omega⟩ := (he_def ⟨0, by omega⟩).symm
  have hfin_last : ∀ i : Fin (Fintype.card V), i.val + 1 = Fintype.card V →
      i + 1 = ⟨0, by omega⟩ := fun i h => by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V), h]
  have hfin_lt : ∀ (i : Fin (Fintype.card V)) (hlt : i.val + 1 < Fintype.card V),
      i + 1 = ⟨i.val + 1, hlt⟩ := fun i hlt => by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V),
      Nat.mod_eq_of_lt hlt]
  have hadj : ∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1)) := by
    intro i
    have hi_len : i.val < c.length := by rw [hcard]; exact i.isLt
    have hadj_i := c.adj_getVert_succ hi_len
    rw [hgetVert_eq i.val i.isLt] at hadj_i
    by_cases hlast : i.val + 1 = Fintype.card V
    · have hi1 := hfin_last i hlast
      have hgv : c.getVert (i.val + 1) = e (i + 1) := by
        rw [hlast, hi1]; exact hlast_eq
      rwa [hgv] at hadj_i
    · have hi_lt : i.val + 1 < Fintype.card V := by omega
      have hi1 := hfin_lt i hi_lt
      have hgv : c.getVert (i.val + 1) = e (i + 1) := by
        rw [hi1]; exact hgetVert_eq (i.val + 1) hi_lt
      rwa [hgv] at hadj_i
  have hedges : ∀ x y : V, s(x, y) ∈ c.edges ↔
      ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1)) := by
    intro x y
    rw [Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨i, hi, hs⟩
      have hiV : i < Fintype.card V := hcard ▸ hi
      refine ⟨⟨i, hiV⟩, ?_⟩
      rw [← hs, hgetVert_eq i hiV]
      by_cases hlast : i + 1 = Fintype.card V
      · have hi1 := hfin_last ⟨i, hiV⟩ hlast
        rw [hlast, hi1, hlast_eq]
      · have hi_lt : i + 1 < Fintype.card V := by omega
        have hi1 := hfin_lt ⟨i, hiV⟩ hi_lt
        rw [hi1, hgetVert_eq (i + 1) hi_lt]
    · rintro ⟨i, hs⟩
      refine ⟨i.val, by rw [hcard]; exact i.isLt, ?_⟩
      rw [hs, hgetVert_eq i.val i.isLt]
      by_cases hlast : i.val + 1 = Fintype.card V
      · have hi1 := hfin_last i hlast
        rw [hlast, hi1, hlast_eq]
      · have hi_lt : i.val + 1 < Fintype.card V := by omega
        have hi1 := hfin_lt i hi_lt
        rw [hi1, hgetVert_eq (i.val + 1) hi_lt]
  exact ⟨hn3, e, hadj, hedges⟩

/-- Two-step rotation symmetry forces another cycle at minimum degree three. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u, 3 ≤ G.degree u) → ∀ (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (e : Fin n ≃ V),
    (∀ x y, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y)=s(e i,e (i+1))) →
    (∀ i j, G.Adj (e i) (e j) → G.Adj (e (i+2)) (e (j+2))) →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset

open scoped Classical in
/-- The unmatched, undominated residual with a specific broken two-step rotation. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_four : ∀ u, G.degree u=4) (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V), M ≤ G ∧ e ∈ c.edges ∧
      (∀ u, M.degree u ≤ 1) ∧ (∀ u, M.degree u = 0 → u ∈ e) ∧
      (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
    (¬ ∃ I : Finset V, I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, s(x,y) ∉ c.edges) ∧
      (∀ u : V, u ∉ I → (∃ x ∈ I, s(u,x) ∈ c.edges) →
        ∃ w ∈ I, G.Adj u w ∧ s(u,w) ∉ c.edges)) →
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (e : Fin n ≃ V),
    (∀ x y, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y)=s(e i,e (i+1))) →
    ∀ i j : Fin n, G.Adj (e i) (e j) → ¬G.Adj (e (i+2)) (e (j+2)) →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset
end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1
end

-- BEGIN LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R1.H2.R1
section

/-! A whole complementary cycle occupying an interval admits a local rerouting.
If no such interval exists, a minimum-span block yields four alternating
positions in two distinct complementary components. -/
namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1
open SimpleGraph Finset LovaszPlummerConjecture

private theorem interval_block {n : ℕ} {T : Type} [NeZero n] (tag : Fin n → T) (nc : ∀ a b u w : Fin n,a<b → b<u → u<w → tag a=tag u → tag b=tag w → tag a=tag b) :
    ∃ i lo hi : Fin n, lo≤hi ∧ ∀ j,tag j=tag i ↔ lo≤j ∧ j≤hi := by
  classical
  let group (i : Fin n) := univ.filter (fun j => tag j=tag i)
  have mem (i j : Fin n) : j∈group i ↔ tag j=tag i := by simp [group]
  have pos (i : Fin n) : (group i).Nonempty := ⟨i,(mem i i).mpr rfl⟩
  let low (i : Fin n) := (group i).min' (pos i)
  let high (i : Fin n) := (group i).max' (pos i)
  have atLow (i : Fin n) : tag (low i)=tag i := (mem ..).mp (min'_mem ..)
  have atHigh (i : Fin n) : tag (high i)=tag i := (mem ..).mp (max'_mem ..)
  have inside {i j : Fin n} (eq : tag j=tag i) : low i≤j ∧ j≤high i :=
    ⟨min'_le _ _ ((mem i j).mpr eq),le_max' _ _ ((mem i j).mpr eq)⟩
  obtain ⟨i,_,least⟩ := exists_min_image (univ : Finset (Fin n)) (fun j => (high j).val-(low j).val) univ_nonempty
  refine ⟨i,low i,high i,(inside (i:=i) rfl).1.trans (inside (i:=i) rfl).2,?_⟩
  intro j
  refine ⟨inside,?_⟩
  rintro ⟨left,right⟩
  by_contra miss
  have lj : low i<j := lt_of_le_of_ne left (fun eq => miss (eq ▸ atLow i))
  have jr : j<high i := lt_of_le_of_ne right (fun eq => miss (eq ▸ atHigh i))
  have lsmall : low i<low j := by
    by_contra! le
    have strict : low j<low i := lt_of_le_of_ne le (fun eq => miss ((atLow j).symm.trans ((congrArg tag eq).trans (atLow i))))
    have equal := nc _ _ _ _ strict lj jr (atLow j) ((atLow i).trans (atHigh i).symm)
    exact miss ((atLow j).symm.trans (equal.trans (atLow i)))
  have rsmall : high j<high i := by
    by_contra! le
    have strict : high i<high j := lt_of_le_of_ne le (fun eq => miss ((atHigh j).symm.trans ((congrArg tag eq.symm).trans (atHigh i))))
    have equal := nc _ _ _ _ lj jr strict ((atLow i).trans (atHigh i).symm) (atHigh j).symm
    exact miss (equal.symm.trans (atLow i))
  have narrower := least j (mem_univ _)
  have nonneg := (inside (i:=j) rfl).1.trans (inside (i:=j) rfl).2
  change (low i).val<(low j).val at lsmall
  change (high j).val<(high i).val at rsmall
  change (low j).val≤(high j).val at nonneg
  omega

/-- A whole complementary component occupying a linear interval of a marked
cyclic indexing suffices, with no other structural restrictions. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x,G.degree x=4) → ∀ (v : V) (c : G.Walk v v),IsHamiltonianCycle G c →
    ∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
    (∀ x y : V,s(x,y)∈c.edges ↔ ∃ i : Fin n,s(x,y)=s(e i,e (i+1))) →
    ∀ (q : (G\c.toSubgraph.spanningCoe).ConnectedComponent) (lo hi : Fin n),lo≤hi →
    (∀ j : Fin n,e j∈q.supp ↔ lo≤j ∧ j≤hi) →
    ∃ (w : V) (d : G.Walk w w),IsHamiltonianCycle G d ∧ d.edges.toFinset≠c.edges.toFinset

open scoped Classical in
/-- The residual has no interval component and two complementary components
have explicitly alternating positions in the marked order. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_four : ∀ u, G.degree u=4) (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V), M ≤ G ∧ e ∈ c.edges ∧
      (∀ u, M.degree u ≤ 1) ∧ (∀ u, M.degree u = 0 → u ∈ e) ∧
      (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
    (¬ ∃ I : Finset V, I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, s(x,y) ∉ c.edges) ∧
      (∀ u : V, u ∉ I → (∃ x ∈ I, s(u,x) ∈ c.edges) →
        ∃ w ∈ I, G.Adj u w ∧ s(u,w) ∉ c.edges)) →
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (e : Fin n ≃ V),
    (∀ x y, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y)=s(e i,e (i+1))) →
    ∀ i j : Fin n, G.Adj (e i) (e j) → ¬G.Adj (e (i+2)) (e (j+2)) →
    (∀ (q : (G\c.toSubgraph.spanningCoe).ConnectedComponent) (lo hi : Fin n),lo≤hi →
      ¬∀ s : Fin n,e s∈q.supp ↔ lo ≤ s ∧ s≤hi) →
    (∃ a b u w : Fin n,a<b ∧ b<u ∧ u<w ∧
      (G\c.toSubgraph.spanningCoe).Reachable (e a) (e u) ∧
      (G\c.toSubgraph.spanningCoe).Reachable (e b) (e w) ∧
      ¬(G\c.toSubgraph.spanningCoe).Reachable (e a) (e b)) →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset
end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1
end
-- STEP LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R1.H2.R1.H1
example : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R1.H2.R1.H1
-- END LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R1.H2.R1

-- BEGIN LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1
section

/-! A complete three-by-three bipartite subgraph can be detected from the marked cycle in every quartic host. -/
namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
open SimpleGraph Finset LovaszPlummerConjecture

private lemma rim_degree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : IsHamiltonianCycle G c) (x : V) :
    letI := Classical.decRel c.toSubgraph.spanningCoe.Adj
    c.toSubgraph.spanningCoe.degree x = 2 := by
  classical
  let R := c.toSubgraph.spanningCoe
  have card : (R.neighborSet x).ncard = R.degree x := by
    rw [Set.ncard_eq_toFinset_card']
    exact R.card_neighborFinset_eq_degree x
  exact card.symm.trans (hc.1.ncard_neighborSet_toSubgraph_eq_two (hc.2 x))

private theorem no_three {V : Type} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj] {z r s t : V}
    (bound : K.degree z≤2) (rs : r≠s) (rt : r≠t) (st : s≠t)
    (hr : K.Adj z r) (hs : K.Adj z s) (ht : K.Adj z t) : False := by
  have sub : ({r,s,t} : Finset V)⊆K.neighborFinset z := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> apply (K.mem_neighborFinset _ _).mpr <;> assumption
  have card := card_le_card sub
  have count : ({r,s,t} : Finset V).card=3 := by simp [rs,rt,st]
  rw [count,card_neighborFinset_eq_degree] at card
  omega

private theorem touches {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (c : G.Walk v v)
    (hc : IsHamiltonianCycle G c) (l r : Fin 3 ↪ V) (all : ∀ i j,G.Adj (l i) (r j))
    (bound : ∀ i,G.degree (l i)≤4) (i : Fin 3) : ∃ j,s(l i,r j)∈c.edges := by
  classical
  by_contra! misses
  let R := c.toSubgraph.spanningCoe
  let F := G\R
  have sub : R.neighborFinset (l i) ⊆ G.neighborFinset (l i) := fun x hx =>
    (G.mem_neighborFinset ..).mpr (c.toSubgraph.spanningCoe_le ((R.mem_neighborFinset ..).mp hx))
  have two : R.degree (l i)=2 := rim_degree hc _
  have small : F.degree (l i)≤2 := by
    change (G\R).degree (l i)≤2
    rw [←card_neighborFinset_eq_degree,neighborFinset_sdiff,card_sdiff_of_subset sub,
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,two]
    have := bound i
    omega
  have adjacent (j) : F.Adj (l i) (r j) :=
    ⟨all i j,fun h => misses j (Walk.adj_toSubgraph_iff_mem_edges.mp h)⟩
  exact no_three F small (r.injective.ne (by decide : (0:Fin 3)≠1))
    (r.injective.ne (by decide : (0:Fin 3)≠2)) (r.injective.ne (by decide : (1:Fin 3)≠2))
    (adjacent 0) (adjacent 1) (adjacent 2)

/-- Local exchanges on three pairs in an arbitrary finite simple graph.
All adjacencies on a vertex outside the six displayed ones are preserved. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (c : G.Walk v v),IsHamiltonianCycle G c →
    ∀ l r : Fin 3 ↪ V,(∀ i j,G.Adj (l i) (r j)) → (∀ i,∃ j,s(l i,r j)∈c.edges) →
    ∃ (w : V) (d : G.Walk w w),IsHamiltonianCycle G d ∧ d.edges.toFinset≠c.edges.toFinset ∧
      ∀ x y,((∀ i,x≠l i ∧ x≠r i) ∨ (∀ j,y≠l j ∧ y≠r j)) →
        (s(x,y)∈d.edges ↔ s(x,y)∈c.edges)

open scoped Classical in
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_four : ∀ u, G.degree u=4) (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V), M ≤ G ∧ e ∈ c.edges ∧
      (∀ u, M.degree u ≤ 1) ∧ (∀ u, M.degree u = 0 → u ∈ e) ∧
      (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
    (¬ ∃ I : Finset V, I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, s(x,y) ∉ c.edges) ∧
      (∀ u : V, u ∉ I → (∃ x ∈ I, s(u,x) ∈ c.edges) →
        ∃ w ∈ I, G.Adj u w ∧ s(u,w) ∉ c.edges)) →
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (e : Fin n ≃ V),
    (∀ x y, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y)=s(e i,e (i+1))) →
    ∀ i j : Fin n, G.Adj (e i) (e j) → ¬G.Adj (e (i+2)) (e (j+2)) →
    (∀ (q : (G\c.toSubgraph.spanningCoe).ConnectedComponent) (lo hi : Fin n),lo≤hi →
      ¬∀ s : Fin n,e s∈q.supp ↔ lo ≤ s ∧ s≤hi) →
    (∃ a b u w : Fin n,a<b ∧ b<u ∧ u<w ∧
      (G\c.toSubgraph.spanningCoe).Reachable (e a) (e u) ∧
      (G\c.toSubgraph.spanningCoe).Reachable (e b) (e w) ∧
      ¬(G\c.toSubgraph.spanningCoe).Reachable (e a) (e b)) →
    (¬∃ l r : Fin 3 ↪ V,∀ i j,G.Adj (l i) (r j)) →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset
end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
-- STEP LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
example : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- END LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1

-- BEGIN LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen.R1
section

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen.R1 of Thomassen (1998): regular graphs of large degree.
-- Credit: @bradenchurch
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_variants_thomassen_R1

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), 300 ≤ r → (∀ v, G.degree v = r) →
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
      ∃ I : Finset V,
        (∀ x ∈ I, ∀ y ∈ I, s(x, y) ∉ c.edges) ∧
        (∀ u : V, u ∉ I → ∃ w ∈ I, G.Adj u w ∧ s(u, w) ∉ c.edges)

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    ∀ I : Finset V,
      (∀ x ∈ I, ∀ y ∈ I, s(x, y) ∉ c.edges) →
      (∀ u : V, u ∉ I → ∃ w ∈ I, G.Adj u w ∧ s(u, w) ∉ c.edges) →
      ∃ (w : V) (c' : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G c' ∧
        c'.edges.toFinset ≠ c.edges.toFinset
end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_variants_thomassen_R1
end
-- STEP LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen.R1.H1
example : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_variants_thomassen_R1.H1 := by
  unfold OMA.R_LovaszPlummerConjecture_sheehan_conjecture_variants_thomassen_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen.R1.H1
-- STEP LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen.R1.H2
example : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_variants_thomassen_R1.H2 := by
  unfold OMA.R_LovaszPlummerConjecture_sheehan_conjecture_variants_thomassen_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen.R1.H2
-- END LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen.R1

-- BEGIN LychrelNumbers.no_lychrel_numbers_base10.R1
section

-- Credit: @PetrouilFan
-- Reduction of the base-10 Lychrel conjecture.  Upstream proves the equivalence
-- `eventually_palindrome_base10` and verifies a concrete palindrome witness for n = 56.
-- The single verified witness is isolated as H1; the genuinely open tail is H2.

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1

open LychrelNumbers

-- Verified finite witness: 56 reaches a palindrome (upstream eventually_palindrome_56).
def H1 : Prop := ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] 56)

-- The genuinely open tail: every other positive integer eventually reaches a palindrome.
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 56 → ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)
end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1
end
-- STEP LychrelNumbers.no_lychrel_numbers_base10.R1.H1
example : OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1.H1 := by
  unfold OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP LychrelNumbers.no_lychrel_numbers_base10.R1.H1
-- END LychrelNumbers.no_lychrel_numbers_base10.R1

-- BEGIN Mandelbrot.density_of_hyperbolicity_general_exponent.R1
section

/-!
# Density of hyperbolicity for multibrots

The target asks that attracting-cycle parameters are dense in the multibrot set of every
exponent `n ≥ 2`. The pinned module proves the bridge `multibrotSet_eq`: the multibrot set is
exactly the bounded-orbit set. This reduction separates that proved escape-radius
characterisation from the genuinely open density-of-hyperbolicity core on bounded orbits.
-/

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1

open Mandelbrot

-- Reduction Mandelbrot.density_of_hyperbolicity_general_exponent.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-- Open core: attracting-cycle parameters are dense in the bounded-orbit set of every
    multibrot exponent `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    {c : ℂ | ∀ k, ‖(fun z ↦ z ^ n + c)^[k] 0‖ ≤ 2 ^ (n - 1 : ℝ)⁻¹} ⊆
      closure {c | ∃ m z, IsAttractingCycle (fun z ↦ z ^ n + c) m z}

/-- Proved bridge (`Mandelbrot.multibrotSet_eq`, Mandelbrot.lean:54): the multibrot set is
    exactly the bounded-orbit set. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    multibrotSet n = {c : ℂ | ∀ k, ‖(fun z ↦ z ^ n + c)^[k] 0‖ ≤ 2 ^ (n - 1 : ℝ)⁻¹}
end OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1
end
-- STEP Mandelbrot.density_of_hyperbolicity_general_exponent.R1.H2
example : OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1.H2 := by
  unfold OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mandelbrot.density_of_hyperbolicity_general_exponent.R1.H2
-- END Mandelbrot.density_of_hyperbolicity_general_exponent.R1

-- BEGIN ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy.R1
section

/-! # Permutation averaging for the Manickam–Miklós–Singhi bound

We isolate the nonnegative-edge estimate for the explicit cyclic double
intervals in Pokrovskiy's paper (arXiv:1308.2176, Theorem 1.5).
The averaging argument below allows an arbitrary indexed family of k-sets. -/

namespace OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1

open Finset ManickamMiklosSinghiConjecture

-- The independent quadratic-range theorem of Chowdhury, Sarkis and Shahriari.
def H1 : Prop := ∀ (n k : ℕ), 1 ≤ k → 8*k^2 ≤ n → ∀ x : Fin n → ℝ,
    ∑ v, x v = 0 → (n-1).choose (k-1) ≤ nonnegSubsetCount n k x

-- Only the remaining range needs the sparse cyclic estimate. It involves
-- n(k-1)^2 indexed double intervals and no arbitrary k-subsets.
def H2 : Prop := ∀ (n k : ℕ), 2 ≤ k → 10^46*k ≤ n → n < 8*k^2 → ∀ (hn : 2*k ≤ n)
    (x : Fin n → ℝ), ∑ v, x v = 0 →
    let E := fun a : Fin n × Fin (k-1) × Fin (k-1) =>
      univ.image (fun t : Fin k => a.1 + (⟨if t.val ≤ a.2.1.val then t.val else t.val+a.2.2.val+1,
        by have := t.isLt; have := a.2.2.isLt; split <;> omega⟩ : Fin n))
    k*(k-1)^2 ≤ (univ.filter (fun a => 0 ≤ ∑ v ∈ E a, x v)).card

-- Averaging over permutations transfers the edge frequency to all k-sets.
lemma average {n k : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (E : ι → Finset (Fin n)) (hE : ∀ a, (E a).card = k)
    (x : Fin n → ℝ) (d : ℕ)
    (lower : ∀ σ : Equiv.Perm (Fin n),
      d ≤ (univ.filter (fun a : ι => 0 ≤ ∑ v ∈ E a, x (σ v))).card) :
    d * n.choose k ≤ Fintype.card ι * nonnegSubsetCount n k x := by
  classical
  let U := (univ : Finset (Fin n)).powersetCard k
  let good (s : Finset (Fin n)) : ℕ := if 0 ≤ ∑ v ∈ s, x v then 1 else 0
  let mass (s : Finset (Fin n)) := ∑ σ : Equiv.Perm (Fin n), good (s.map σ.toEmbedding)
  let a₀ : ι := Classical.choice ‹Nonempty ι›
  let M := mass (E a₀)
  have same (s : Finset (Fin n)) (hs : s.card = k) : mass s = M := by
    obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq (E a₀) s ((hE a₀).trans hs.symm)
    rw [← hp]
    calc
      mass ((E a₀).map p.toEmbedding) =
          ∑ σ : Equiv.Perm (Fin n), good ((E a₀).map ((σ * p).toEmbedding)) := by
            apply sum_congr rfl
            intro σ _
            rw [map_map]
            rfl
      _ = M := Equiv.sum_comp (Equiv.mulRight p) (fun σ : Equiv.Perm (Fin n) => good ((E a₀).map σ.toEmbedding))
  have total (σ : Equiv.Perm (Fin n)) :
      ∑ s ∈ U, good (s.map σ.toEmbedding) = nonnegSubsetCount n k x := by
    have permutes : U.map (mapEmbedding σ.toEmbedding).toEmbedding = U := by
      dsimp [U]
      rw [← powersetCard_map]
      simp
    calc
      _ = ∑ s ∈ U.map (mapEmbedding σ.toEmbedding).toEmbedding, good s := (sum_map ..).symm
      _ = _ := by rw [permutes]; simp [U, good, nonnegSubsetCount]
  let N := Fintype.card (Equiv.Perm (Fin n))
  have complete : U.card * M = N * nonnegSubsetCount n k x := by
    calc
      U.card * M = ∑ s ∈ U, mass s := by
        rw [sum_congr rfl (fun s h => same s (mem_powersetCard.mp h).2)]
        exact (sum_const_nat (fun _ _ => rfl)).symm
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ U, good (s.map σ.toEmbedding) := sum_comm
      _ = _ := by simp [total, N]
  have sparse : N*d ≤ Fintype.card ι * M := by
    calc
      N*d = ∑ _σ : Equiv.Perm (Fin n), d := by simp [N]
      _ ≤ ∑ σ : Equiv.Perm (Fin n), ∑ a : ι, good ((E a).map σ.toEmbedding) := by
        apply sum_le_sum
        intro σ _
        simpa [good, sum_map] using lower σ
      _ = ∑ a : ι, mass (E a) := sum_comm
      _ = _ := by simp [same _ (hE _)]
  have cU : U.card = n.choose k := by simp [U]
  have h := Nat.mul_le_mul_right U.card sparse
  rw [Nat.mul_assoc (Fintype.card ι), Nat.mul_comm M U.card, complete] at h
  apply Nat.le_of_mul_le_mul_left (c := N)
  · simpa only [cU, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  · exact Fintype.card_pos
end OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1
end
-- STEP ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy.R1.H1
example : OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1.H1 := by
  unfold OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy.R1.H1
-- STEP ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy.R1.H2
example : OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1.H2 := by
  unfold OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_variants_pokrovskiy_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy.R1.H2
-- END ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy.R1

-- BEGIN Mathoverflow34145.rectangles_pack_square_501_div_500.R1
section

-- Credit: @steveDOTdigital
namespace OMA.R_Mathoverflow34145_rectangles_pack_square_501_div_500_R1

open Mathoverflow34145 Set

private theorem in_square (p : ℝ × ℝ) (hx : p.1 ∈ Icc 0 (501/500))
    (hy : p.2 ∈ Icc 0 (501/500)) :
    p ∈ Rectangle.toSet ⟨501/500, 501/500, (0, 0), 0⟩ := by
  let s : ℝ := 501/500
  have hs : 0 < s := by norm_num [s]
  refine ⟨scale s s (p.1/s, p.2/s), ⟨(p.1/s, p.2/s), ?_, rfl⟩, ?_⟩
  · exact ⟨div_nonneg hx.1 hs.le, (div_le_one hs).2 hx.2,
      div_nonneg hy.1 hs.le, (div_le_one hs).2 hy.2⟩
  · ext <;> simp [rigidMotion, scale, s] <;> ring

-- Finite packing certificate for rectangles with denominators 1 through 1023.
def H1 : Prop :=
  ∃ f : Configuration, (∀ n < 1023, (f.rect n).toSet ⊆ Icc 0 1 ×ˢ Icc 0 1) ∧
    ∀ m < 1023, ∀ n < 1023, m ≠ n →
      interior (f.rect m).toSet ∩ interior (f.rect n).toSet = ∅

-- The infinite tail fits across shelves of heights 1/1024, 1/2048, ...
-- above the unit square.
def H2 : Prop :=
  ∃ t : Configuration, (∀ n ≥ 1023, (t.rect n).toSet ⊆ Icc 0 1 ×ˢ Icc 1 (501/500)) ∧
    ∀ m ≥ 1023, ∀ n ≥ 1023, m ≠ n →
      interior (t.rect m).toSet ∩ interior (t.rect n).toSet = ∅
end OMA.R_Mathoverflow34145_rectangles_pack_square_501_div_500_R1
end
-- STEP Mathoverflow34145.rectangles_pack_square_501_div_500.R1.H1
example : OMA.R_Mathoverflow34145_rectangles_pack_square_501_div_500_R1.H1 := by
  unfold OMA.R_Mathoverflow34145_rectangles_pack_square_501_div_500_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mathoverflow34145.rectangles_pack_square_501_div_500.R1.H1
-- STEP Mathoverflow34145.rectangles_pack_square_501_div_500.R1.H2
example : OMA.R_Mathoverflow34145_rectangles_pack_square_501_div_500_R1.H2 := by
  unfold OMA.R_Mathoverflow34145_rectangles_pack_square_501_div_500_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mathoverflow34145.rectangles_pack_square_501_div_500.R1.H2
-- END Mathoverflow34145.rectangles_pack_square_501_div_500.R1

-- BEGIN Mathoverflow75792.complexity_two_pow.R1
section

-- Reduction Mathoverflow75792.complexity_two_pow.R1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1

/-- Proved upper bound: `2^n` is reachable in `2*n` steps (upstream `Reachable.pow`). -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Mathoverflow75792.Reachable (2 ^ n) (2 * n)

/-- Open minimality: no `n' < 2*n` reaches `2^n`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ n' < 2 * n, ¬ Mathoverflow75792.Reachable (2 ^ n) n'
end OMA.R_Mathoverflow75792_complexity_two_pow_R1
end
-- STEP Mathoverflow75792.complexity_two_pow.R1.H1
example : OMA.R_Mathoverflow75792_complexity_two_pow_R1.H1 := by
  unfold OMA.R_Mathoverflow75792_complexity_two_pow_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Mathoverflow75792.complexity_two_pow.R1.H1
-- END Mathoverflow75792.complexity_two_pow.R1
