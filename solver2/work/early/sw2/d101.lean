import Mathlib
import FormalConjectures.ErdosProblems.«233»
import FormalConjectures.ErdosProblems.«234»
import FormalConjectures.ErdosProblems.«236»
import FormalConjectures.ErdosProblems.«23»
import FormalConjectures.ErdosProblems.«240»
import FormalConjectures.ErdosProblems.«241»
import FormalConjectures.ErdosProblems.«244»
import FormalConjectures.ErdosProblems.«25»
import FormalConjectures.ErdosProblems.«261»
import FormalConjectures.ErdosProblems.«264»
set_option maxHeartbeats 40000

-- ANC R Erdos23.erdos_23.variants.n5.R3
section

/-! Removing one vertex leaves five cyclic colour classes in the first case.
Triangle-freeness forbids edges between two neighbours of the removed vertex.
The five candidate cuts account for these absent edges before reinstating
that vertex on its cheaper side. The edge bookkeeping lemmas erase_total,
edge_sum and cut_subgraph are from the existing R2 reduction. -/

open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos23_erdos_23_variants_n5_R3

def H1 : Prop := ∀ a t : Fin 5 → ℕ, (∑ i, a i) = 24 → t ≤ a →
  ∃ i, a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤ 25+t i*t (i+1)

def H2 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
    g u+1=g v ∨ g v+1=g u) →
  ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u=f v then 1 else 0) ≤ (50:ℕ)

lemma erase_total {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j = w j i) (diag : w x x=0) :
    (∑ i ∈ W, ∑ j ∈ W, w i j) =
      (∑ i ∈ W.erase x, ∑ j ∈ W.erase x, w i j) + 2*(∑ j ∈ W.erase x,w x j) := by
  let T := W.erase x
  have nx : x∉T := notMem_erase _ _
  have eqW : insert x T = W := insert_erase hx
  change (∑ i ∈ W, ∑ j ∈ W, w i j) = (∑ i ∈ T,∑ j ∈ T,w i j)+2*∑ j ∈ T,w x j
  conv_lhs => rw [←eqW]
  simp only [sum_insert nx,diag,zero_add,sum_add_distrib]
  have swap : (∑ i ∈ T,w i x) = ∑ i ∈ T,w x i := sum_congr rfl (fun i _ => sym i x)
  omega

lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2*G.edgeFinset.card := by
  classical
  rw [←G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.sum_boole]

lemma cut_subgraph (G : SimpleGraph (Fin 25)) (c : Fin 25 → Bool)
    (cut : (∑ i,∑ j, if G.Adj i j ∧ c i=c j then 1 else 0) ≤ (50:ℕ)) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  let H : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i≠c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
    loopless := ⟨fun v h => h.2 rfl⟩ }
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i=c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  letI : DecidableRel M.Adj := fun _ _ => Classical.propDecidable _
  let e : Bool ≃ Fin 2 := Fintype.equivFin Bool
  refine ⟨H,fun _ _ h => h.1,⟨SimpleGraph.Coloring.mk (fun i => e (c i))
    (fun h eq => h.2 (e.injective eq))⟩,?_⟩
  have diff : G.edgeFinset \ H.edgeFinset = M.edgeFinset := by
    apply Finset.ext
    intro t
    induction t using Sym2.inductionOn with
    | _ i j =>
      constructor
      · intro h
        obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp h
        have ge : G.Adj i j := SimpleGraph.mem_edgeFinset.mp hg
        have eq : c i=c j := by
          by_contra ne
          exact hn (SimpleGraph.mem_edgeFinset.mpr (show H.Adj i j from ⟨ge,ne⟩))
        exact SimpleGraph.mem_edgeFinset.mpr (show M.Adj i j from ⟨ge,eq⟩)
      · intro h
        have mh : M.Adj i j := SimpleGraph.mem_edgeFinset.mp h
        apply Finset.mem_sdiff.mpr
        exact ⟨SimpleGraph.mem_edgeFinset.mpr mh.1,fun hh =>
          (show H.Adj i j from SimpleGraph.mem_edgeFinset.mp hh).2 mh.2⟩
  have edges := edge_sum M
  have bound : 2*M.edgeFinset.card ≤ (50:ℕ) := by
    apply edges.symm.le.trans
    apply le_trans _ cut
    apply le_of_eq
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    by_cases h : G.Adj i j ∧ c i=c j
    · simp [h,show M.Adj i j from h]
    · simp [h,show ¬M.Adj i j from h]
  rw [diff]; omega


lemma exceptional (cert : H1) (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (x : Fin 25) (g : Fin 25 → Fin 5)
    (hom : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → g u+1=g v ∨ g v+1=g u) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u=f v then 1 else 0) ≤ (50:ℕ) := by
  classical
  let W := univ.erase x
  let tag (i : Fin 5) (u : Fin 25) : ℕ := if g u=i then 1 else 0
  let nbr (i : Fin 5) (u : Fin 25) : ℕ := if G.Adj x u then tag i u else 0
  let a (i : Fin 5) := ∑ u ∈ W, tag i u
  let t (i : Fin 5) := ∑ u ∈ W, nbr i u
  have total : ∑ i, a i = 24 := by
    dsimp [a]
    rw [sum_comm]
    simp [tag,W]
  have sub (i u) : nbr i u ≤ tag i u := by by_cases h : G.Adj x u <;> simp [nbr,h]
  obtain ⟨i,small⟩ := cert a t total (fun i => sum_le_sum fun u _ => sub i u)
  let paint (i j : Fin 5) : Bool := decide (j=i ∨ j=i+1 ∨ j=i+3)
  have onlyPair : ∀ i j k : Fin 5, (j+1=k ∨ k+1=j) → paint i j=paint i k →
      (j=i ∧ k=i+1) ∨ (j=i+1 ∧ k=i) := by decide
  let col (u : Fin 25) := paint i (g u)
  let cost (u v : Fin 25) : ℕ := if G.Adj u v ∧ col u=col v then 1 else 0
  have bound (u) (hu : u∈W) (v) (hv : v∈W) :
      cost u v + (nbr i u*nbr (i+1) v + nbr (i+1) u*nbr i v) ≤
      tag i u*tag (i+1) v + tag (i+1) u*tag i v := by
    by_cases good : G.Adj u v ∧ col u=col v
    · have no : ¬(G.Adj x u ∧ G.Adj x v) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨h.1,h.2,good.1⟩)
      have vanish (j k : Fin 5) : nbr j u*nbr k v = 0 := by
        by_cases e : G.Adj x u
        · simp [nbr,e, show ¬G.Adj x v from fun ev => no ⟨e,ev⟩]
        · simp [nbr,e]
      rw [vanish,vanish]
      rcases onlyPair i _ _ (hom _ _ (mem_erase.mp hu).1 (mem_erase.mp hv).1 good.1) good.2 with hh|hh <;>
        simp [cost,good,tag,hh.1,hh.2]
    · simp only [cost,if_neg good,zero_add]
      exact Nat.add_le_add (Nat.mul_le_mul (sub ..) (sub ..)) (Nat.mul_le_mul (sub ..) (sub ..))
  have box (p q : Fin 25 → ℕ) :
      (∑ u ∈ W, ∑ v ∈ W, p u*q v) = (∑ u ∈ W,p u)*(∑ v ∈ W,q v) := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
  have core := sum_le_sum (s := W) (fun u hu => sum_le_sum (s := W) (fun v hv => bound u hu v hv))
  simp only [sum_add_distrib,box] at core
  change _ + (t i*t (i+1)+t (i+1)*t i) ≤ a i*a (i+1)+a (i+1)*a i at core
  rw [Nat.mul_comm (t (i+1)), Nat.mul_comm (a (i+1))] at core
  let count (b : Bool) := ∑ u ∈ W, if G.Adj x u ∧ b=col u then (1:ℕ) else 0
  have rows : ∀ i j : Fin 5,
      (if true=paint i j then 1 else 0) =
        (if j=i then 1 else 0)+(if j=i+1 then 1 else 0)+(if j=i+3 then 1 else (0:ℕ)) ∧
      (if false=paint i j then 1 else 0) =
        (if j=i+2 then 1 else 0)+(if j=i+4 then 1 else (0:ℕ)) := by decide
  have ct : count true = t i + t (i+1) + t (i+3) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj x u
    · simpa [col,tag,nbr,h] using (rows i (g u)).1
    · simp [h,nbr]
  have cf : count false = t (i+2)+t (i+4) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj x u
    · simpa [col,tag,nbr,h] using (rows i (g u)).2
    · simp [h,nbr]
  obtain ⟨b,hb⟩ : ∃ b, count b = min (t i + t (i+1)+t (i+3)) (t (i+2)+t (i+4)) := by
    rw [←ct,←cf]
    rcases le_total (count true) (count false) with h|h
    · exact ⟨true,(min_eq_left h).symm⟩
    · exact ⟨false,(min_eq_right h).symm⟩
  let f (u : Fin 25) := if u=x then b else col u
  let w (u v : Fin 25) : ℕ := if G.Adj u v ∧ f u=f v then 1 else 0
  have sy (u v) : w u v=w v u := by simp [w,G.adj_comm u v,eq_comm]
  have parts := erase_total univ (mem_univ x) w sy (by simp [w])
  have row : (∑ u ∈ W,w x u) = count b := by
    apply sum_congr rfl
    intro u hu
    simp [w,f,(mem_erase.mp hu).1]
  have keep : (∑ u ∈ W,∑ v ∈ W,w u v) = ∑ u ∈ W,∑ v ∈ W,cost u v := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp [w,cost,f,(mem_erase.mp hu).1,(mem_erase.mp hv).1]
  change (∑ u,∑ v,w u v) = (∑ u ∈ W,∑ v ∈ W,w u v)+2*(∑ u ∈ W,w x u) at parts
  rw [keep,row,hb] at parts
  exact ⟨f,by change (∑ u,∑ v,w u v) ≤ 50; omega⟩
end OMA.R_Erdos23_erdos_23_variants_n5_R3
end

-- BEGIN Erdos23.erdos_23.variants.n5.R3.H2.R1
section

/-!
Split the 25-vertex case according to minimum degree and the existence of a
homomorphism to the eight- or eleven-vertex Andrásfai graph. In the
low-degree case a coloring of the other 24 vertices extends by placing the
removed vertex on the cheaper side. The two homomorphic cases admit cuts
with at most 22 monochromatic edges. The sums count each edge twice.

The one-vertex extension argument follows the existing n5.R2 reduction.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  (∀ x, 9 ≤ G.degree x) → ∃ f : Fin 25 → Fin 11, ∀ u v, G.Adj u v → (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7)

def H2 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 25 → Fin 8, ∀ u v, G.Adj u v → (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)) →
  ∀ x : Fin 25, (∀ u, G.degree x ≤ G.degree u) → G.degree x ≤ 8 →
  (∀ c : Fin 25 → Bool, 50 < (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) + 2*(G.degree x / 2)) →
  ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 50

def H3 : Prop := ∀ G : SimpleGraph (Fin 25),
  (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (∀ u, 9 ≤ G.degree u) →
  ∀ f : Fin 25 → Fin 11, (∀ u v, G.Adj u v → (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7)) →
  ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 44

def H4 : Prop := ∀ G : SimpleGraph (Fin 25),
  (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  ∀ f : Fin 25 → Fin 8, (∀ u v, G.Adj u v → (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)) →
  ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 44

-- The one-vertex extension is copied from the accepted n5.R2 reduction.
lemma extend_color {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j=w j i) (diag : ∀ i,w i i=0) (c : V → Bool) :
    ∃ f : V → Bool, (∑ i ∈ W, ∑ j ∈ W, if f i=f j then w i j else 0) ≤
      (∑ i ∈ W.erase x,∑ j ∈ W.erase x,if c i=c j then w i j else 0) +
        2*((∑ j ∈ W.erase x,w x j)/2) := by
  classical
  let T := W.erase x
  let count (b : Bool) := ∑ j ∈ T, if b=c j then w x j else 0
  have partition : count false + count true = ∑ j ∈ T,w x j := by
    dsimp [count]; rw [←sum_add_distrib]; apply sum_congr rfl; intro j _; cases c j <;> simp
  have pick : ∃ b : Bool, count b ≤ (∑ j ∈ T,w x j)/2 := by
    by_cases b : count false ≤ count true
    · exact ⟨false,by omega⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := pick
  let f i := if i=x then b else c i
  let cost (i j : V) := if f i=f j then w i j else 0
  have sy (i j : V) : cost i j=cost j i := by
    by_cases e : f i=f j
    · simp [cost,e,sym i j]
    · simp [cost,e,Ne.symm e]
  have eq := OMA.R_Erdos23_erdos_23_variants_n5_R3.erase_total W hx cost sy (by simp [cost,diag])
  have agree (i : V) (h : i∈T) : f i=c i := if_neg (mem_erase.mp h).1
  have row : (∑ j ∈ T,cost x j) = count b := by
    apply sum_congr rfl; intro j hj; simp [cost,agree _ hj,f]
  have sub : (∑ i ∈ T,∑ j ∈ T,cost i j) =
      ∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0 := by
    apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
    simp [cost,agree _ hi,agree _ hj]
  refine ⟨f,?_⟩
  change (∑ i ∈ W,∑ j ∈ W,cost i j) ≤ (∑ i ∈ T,∑ j ∈ T,if c i=c j then w i j else 0)+2*((∑ j ∈ T,w x j)/2)
  change (∑ i ∈ W,∑ j ∈ W,cost i j) = (∑ i ∈ T,∑ j ∈ T,cost i j)+2*(∑ j ∈ T,cost x j) at eq
  rw [eq,sub,row]; omega

private theorem extend (G : SimpleGraph (Fin 25)) (x : Fin 25) (c : Fin 25 → Bool) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) ≤ (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) + 2*(G.degree x/2) := by
  let w (u v : Fin 25) : ℕ := if G.Adj u v then 1 else 0
  have sym (u v) : w u v = w v u := by simp only [w,G.adj_comm u v]
  obtain ⟨f,hf⟩ := extend_color univ (mem_univ x) w sym (by simp [w]) c
  have degreeEq : (∑ v ∈ univ.erase x, w x v) = G.degree x := by
    calc
      _ = ∑ v, w x v := by simpa [w] using sum_erase_add univ (w x) (mem_univ x)
      _ = _ := by simp only [w,← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.card_filter]
  have eq (f : Fin 25 → Bool) (i j) : (if f i=f j then w i j else 0) =
      (if G.Adj i j ∧ f i=f j then 1 else 0) := by
    by_cases h : f i=f j <;> simp [h,w]
  exact ⟨f,by simpa only [eq,degreeEq] using hf⟩
end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1
end
-- STEP Erdos23.erdos_23.variants.n5.R3.H2.R1.H1
example : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos23.erdos_23.variants.n5.R3.H2.R1.H1
-- STEP Erdos23.erdos_23.variants.n5.R3.H2.R1.H3
example : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.H3 := by
  unfold OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos23.erdos_23.variants.n5.R3.H2.R1.H3
-- STEP Erdos23.erdos_23.variants.n5.R3.H2.R1.H4
example : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.H4 := by
  unfold OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1.H4
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos23.erdos_23.variants.n5.R3.H2.R1.H4
-- END Erdos23.erdos_23.variants.n5.R3.H2.R1

-- BEGIN Erdos233.erdos_233.R1
section

-- Reduction Erdos233.erdos_233.R1 of Erdős Problem 233
-- Credit: @Oceanswave

/-!
# Dyadic-Block Second-Moment Reduction of Erdős Problem 233 (Heath-Brown Prime Gaps)

Reduces Erdős Problem 233 (`∑_{n < N} (primeGap n)^2 = O(N (log N)^2)`) into two exact, lossless
components:
1. `H1`: **Dyadic-Block Summation Bound** — a uniform bound `C * 2^k * k^2` on every dyadic block
   `∑_{n ∈ [2^k, 2^(k+1))} (primeGap n)^2` implies `∑_{n < N} (primeGap n)^2 = O(N (log N)^2)`.
2. `H2`: **Dyadic-Block Prime-Gap Second Moment** — existence of `C > 0` bounding every dyadic
   block `Ico (2^k) (2^(k+1))` by `C * 2^k * k^2`.
-/

namespace OMA.R_Erdos233_erdos_233_R1

open Filter Asymptotics
open scoped Classical

/-- Dyadic-block summation bound: a uniform bound `C * 2^k * k^2` on the sum of squared prime
gaps over each dyadic interval `[2^k, 2^(k+1))` (`k ≥ 1`) implies the global asymptotic bound
`∑_{n < N} (primeGap n)^2 = O(N * (log N)^2)`. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C →
    (∀ k : ℕ, 1 ≤ k →
      ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 : ℕ) : ℝ) ≤
        C * (2 ^ k : ℝ) * (k : ℝ) ^ 2) →
    (fun N : ℕ => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * (Real.log (N : ℝ)) ^ 2)

/-- Dyadic-block second moment of prime gaps: there exists `C > 0` such that for every `k ≥ 1`,
`∑_{n ∈ [2^k, 2^(k+1))} (primeGap n)^2 ≤ C * 2^k * k^2`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      C * (2 ^ k : ℝ) * (k : ℝ) ^ 2
end OMA.R_Erdos233_erdos_233_R1
end
-- STEP Erdos233.erdos_233.R1.H1
example : OMA.R_Erdos233_erdos_233_R1.H1 := by
  unfold OMA.R_Erdos233_erdos_233_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos233.erdos_233.R1.H1
-- END Erdos233.erdos_233.R1

-- BEGIN Erdos234.erdos_234.R1
section

-- Reduction Erdos234.erdos_234.R1 of Erdős Problem 234
-- Credit: @Oceanswave

/-!
# Rational Cauchy Completeness & Local Atom-Free Continuity Reduction of Erdős Problem 234

Reduces Erdős Problem 234 (`∃ f : ℝ≥0 → ℝ, Continuous f ∧ ∀ c : ℝ≥0, HasDensity {n | primeGap n / log n < c} (f c)`)
into two exact, lossless components:
1. `H1`: **Rational-Sandwich Completeness & Continuity Synthesis Bridge** — bridges `Set.partialDensity`
   to finite `Finset.range` counts, constructs limits at all nonnegative rationals via completeness
   of `ℝ` (`cauchySeq_tendsto_of_complete`), sandwiches every real `c : ℝ≥0` between nearby rationals
   (`exists_rat_btwn`) using the local small-window bound to prove Cauchy convergence for every `c : ℝ≥0`,
   and proves global continuity of the resulting distribution function `f : ℝ≥0 → ℝ`.
2. `H2`: **Rational Cauchy & Local Atom-Free Window Core** — eliminates `∃ f : ℝ≥0 → ℝ`,
   `Continuous f`, `HasDensity`, `Set.partialDensity`, and `Set.ncard` completely, retaining only:
   (a) Cauchy convergence of finite counting densities at nonnegative rationals `q : ℚ`, and
   (b) for every `c : ℝ≥0` and `k ≥ 1`, a window `1 / m` around `c` whose eventual finite-range
   density increment is at most `1 / k`.
-/

namespace OMA.R_Erdos234_erdos_234_R1

open Real Set
open scoped NNReal Classical

/-- Rational-sandwich completeness and continuity synthesis bridge: rational Cauchy convergence plus
local atom-free small-window bounds imply `Erdos234.erdos_234`. -/
def H1 : Prop :=
  ((∀ q : ℚ, 0 ≤ q → ∀ k : ℕ, 1 ≤ k → ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → ∀ N : ℕ, N0 ≤ N →
      |(((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (M : ℝ) -
       (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (N : ℝ)| ≤
        1 / (k : ℝ)) ∧
   (∀ c : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ) + 1 / (m : ℝ))).card : ℝ) / (N : ℝ) -
      (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < max 0 ((c : ℝ) - 1 / (m : ℝ)))).card : ℝ) / (N : ℝ) ≤
        1 / (k : ℝ))) →
  ∃ f : ℝ≥0 → ℝ, Continuous f ∧
    ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / log n < c} (f c)

/-- Rational Cauchy and local atom-free window core: finite-range counting densities of
`primeGap n / log n < q` are Cauchy at all `q : ℚ` (`0 ≤ q`), and around every `c : ℝ≥0` the
density increment across `[max 0 (c - 1/m), c + 1/m)` is eventually arbitrarily small. -/
def H2 : Prop :=
  (∀ q : ℚ, 0 ≤ q → ∀ k : ℕ, 1 ≤ k → ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → ∀ N : ℕ, N0 ≤ N →
    |(((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (M : ℝ) -
     (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (N : ℝ)| ≤
      1 / (k : ℝ)) ∧
  (∀ c : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ) + 1 / (m : ℝ))).card : ℝ) / (N : ℝ) -
    (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < max 0 ((c : ℝ) - 1 / (m : ℝ)))).card : ℝ) / (N : ℝ) ≤
      1 / (k : ℝ))
end OMA.R_Erdos234_erdos_234_R1
end
-- STEP Erdos234.erdos_234.R1.H1
example : OMA.R_Erdos234_erdos_234_R1.H1 := by
  unfold OMA.R_Erdos234_erdos_234_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos234.erdos_234.R1.H1
-- END Erdos234.erdos_234.R1

-- BEGIN Erdos236.erdos_236.R1
section

-- Reduction Erdos236.erdos_236.R1 of Erdős Problem 236
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` `Finset` & `Nat.log 2` Reduction of Erdős Problem 236

Reduces Erdős Problem 236 (`Erdos236.f n = o(Real.log n)`, where `f n` counts representations
`n = p + 2 ^ k` with `p` prime) into two exact, lossless components:
1. `H1`: **Pure-`ℕ` `Finset`/`Nat.log 2` Equivalence & Little-o Bridge** — bridges `List.range` and
   `Nat.log2 n` to `Finset.range (Nat.log 2 n + 1)`, eliminates truncated `ℕ`-subtraction
   `Nat.Prime (n - 2 ^ k)` via `∃ p, p.Prime ∧ p + 2 ^ k = n`, and lifts the pure-`ℕ` ratio bound
   `∀ K ≥ 1, ∃ N, ∀ n ≥ N, K * card ≤ Nat.log 2 n` to `(f n : ℝ) =o[atTop] Real.log`.
2. `H2`: **Pure-`ℕ` Prime-Plus-Power-of-Two Density Core** — eliminates `ℝ`, `Real.log`, `List`,
   `Nat.log2`, `ℕ`-subtraction, and `Asymptotics.IsLittleO`: for every `K ≥ 1`, eventually
   `K * ((Finset.range (Nat.log 2 n + 1)).filter (fun k => ∃ p, p.Prime ∧ p + 2 ^ k = n)).card ≤ Nat.log 2 n`.
-/

namespace OMA.R_Erdos236_erdos_236_R1

open Filter Asymptotics
open scoped Classical

/-- Pure-`ℕ` `Finset`/`Nat.log 2` equivalence and little-o bridge: pure-`ℕ` sublinear bounds on
representations `p + 2 ^ k = n` relative to `Nat.log 2 n` imply `Erdos236.erdos_236`. -/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    K * ((Finset.range (Nat.log 2 n + 1)).filter
      (fun k => ∃ p : ℕ, p.Prime ∧ p + 2 ^ k = n)).card ≤ Nat.log 2 n) →
  (fun n : ℕ => (Erdos236.f n : ℝ)) =o[atTop] (fun n : ℕ => Real.log (n : ℝ))

/-- Pure-`ℕ` prime-plus-power-of-two density core: for every `K ≥ 1`, for all sufficiently large
`n`, the number of `k ≤ Nat.log 2 n` with `n = p + 2 ^ k` (`p` prime) satisfies
`K * card ≤ Nat.log 2 n`. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    K * ((Finset.range (Nat.log 2 n + 1)).filter
      (fun k => ∃ p : ℕ, p.Prime ∧ p + 2 ^ k = n)).card ≤ Nat.log 2 n
end OMA.R_Erdos236_erdos_236_R1
end
-- STEP Erdos236.erdos_236.R1.H1
example : OMA.R_Erdos236_erdos_236_R1.H1 := by
  unfold OMA.R_Erdos236_erdos_236_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos236.erdos_236.R1.H1
-- END Erdos236.erdos_236.R1

-- BEGIN Erdos240.erdos_240.variants.tijdeman_finite.R1
section

-- Reduction Erdos240.erdos_240.variants.tijdeman_finite.R1
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Follows Tijdeman (Compositio Math. 1973), whose proof rests on Baker's theorem; no new result is claimed.

/-!
# Gaps between `P`-smooth numbers, after Tijdeman

* `H1` (Baker's theorem on linear forms in logarithms, Baker 1966–67, quantitative form as in
  Baker's book *Transcendental Number Theory*, Thm 3.1): for a fixed finite set `S` of primes
  there are `C, c > 0` with `|∑_{p ∈ S} b_p log p| ≥ c B^{-C}` whenever the integers `b_p` are
  not all zero and `|b_p| ≤ B`, `B ≥ 2`. (The form is nonzero by unique factorisation.)
* `H2` (bookkeeping for `a P = Nat.nth (· ∈ composedOf P)`): `a P` is strictly increasing,
  takes values in `composedOf P`, and `a P (i+1) ≤ p * a P i` for `p ∈ P`, because
  `p * a P i` is a larger `P`-smooth number.
* `H3` (exponent vectors): for `S`-smooth `x, y > 0`,
  `log y - log x = ∑_{p ∈ S} b_p log p` with `b_p = v_p(y) - v_p(x)` and
  `|b_p| ≤ log (max x y) / log 2`.

Assembly (proved below): for consecutive `x = a P i < y = a P (i+1)`, `y ≤ p₀ x`, so the
`b_p` are `O(log x)`; Baker gives `log (y/x) ≥ c' (log x)^{-C}`, and
`y - x ≥ x log (y/x) ≥ c' x / (log x)^C`.
-/

namespace OMA.R_Erdos240_erdos_240_variants_tijdeman_finite_R1

open Filter Asymptotics

/-- Baker's lower bound for linear forms in logarithms of primes. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (b : ℕ → ℤ) (B : ℝ), 2 ≤ B → (∀ p ∈ S, |(b p : ℝ)| ≤ B) → (∃ p ∈ S, b p ≠ 0) →
      c * B ^ (-C) ≤ |∑ p ∈ S, (b p : ℝ) * Real.log p|

/-- Elementary structure of the enumeration `a P` of `P`-smooth numbers. -/
def H2 : Prop :=
  ∀ P : Set ℕ, P.Finite → P.Nonempty → P ⊆ {p : ℕ | p.Prime} →
    StrictMono (Erdos240.a P) ∧ (∀ i, Erdos240.a P i ∈ Erdos675.composedOf P) ∧
      ∀ p ∈ P, ∀ i, Erdos240.a P (i + 1) ≤ p * Erdos240.a P i

/-- Logarithms of `S`-smooth numbers are integer combinations of `log p`, `p ∈ S`, with
coefficients bounded by `log₂`. -/
def H3 : Prop :=
  ∀ (S : Finset ℕ) (x y : ℕ), 0 < x → 0 < y →
    (∀ p : ℕ, p.Prime → p ∣ x → p ∈ S) → (∀ p : ℕ, p.Prime → p ∣ y → p ∈ S) →
    ∃ b : ℕ → ℤ, Real.log (y : ℝ) - Real.log (x : ℝ) = ∑ p ∈ S, (b p : ℝ) * Real.log p ∧
      ∀ p ∈ S, |(b p : ℝ)| ≤ Real.log ((max x y : ℕ) : ℝ) / Real.log 2
end OMA.R_Erdos240_erdos_240_variants_tijdeman_finite_R1
end
-- STEP Erdos240.erdos_240.variants.tijdeman_finite.R1.H1
example : OMA.R_Erdos240_erdos_240_variants_tijdeman_finite_R1.H1 := by
  unfold OMA.R_Erdos240_erdos_240_variants_tijdeman_finite_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos240.erdos_240.variants.tijdeman_finite.R1.H1
-- STEP Erdos240.erdos_240.variants.tijdeman_finite.R1.H2
example : OMA.R_Erdos240_erdos_240_variants_tijdeman_finite_R1.H2 := by
  unfold OMA.R_Erdos240_erdos_240_variants_tijdeman_finite_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos240.erdos_240.variants.tijdeman_finite.R1.H2
-- STEP Erdos240.erdos_240.variants.tijdeman_finite.R1.H3
example : OMA.R_Erdos240_erdos_240_variants_tijdeman_finite_R1.H3 := by
  unfold OMA.R_Erdos240_erdos_240_variants_tijdeman_finite_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos240.erdos_240.variants.tijdeman_finite.R1.H3
-- END Erdos240.erdos_240.variants.tijdeman_finite.R1

-- BEGIN Erdos241.erdos_241.R1
section

/-! The conjecture f(N) ~ N^(1/3) for the largest subset of {1, ..., N} with distinct sums of
three elements has two halves. The asymptotic lower bound (1 + o(1)) N^(1/3) <= f(N) is the
theorem of Bose and Chowla (Theorems in the additive theory of numbers, Comment. Math. Helv.
1962); it is the catalogue's solved variant Erdos241.erdos_241.variants.lower_bound. The
matching asymptotic upper bound is the open part: the best known constants are those of Green
and of White (Erdos241.erdos_241.variants.upper_bound and upper_bound_white). -/

namespace OMA.R_Erdos241_erdos_241_R1

open Filter Asymptotics

/-- Bose and Chowla: f(N) is at least (1 + o(1)) N^(1/3). -/
def H1 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (Erdos241.f N 3 : ℝ)

/-- The open upper bound: f(N) is at most (1 + o(1)) N^(1/3). -/
def H2 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (Erdos241.f N 3 : ℝ) ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3)
end OMA.R_Erdos241_erdos_241_R1
end
-- STEP Erdos241.erdos_241.R1.H1
example : OMA.R_Erdos241_erdos_241_R1.H1 := by
  unfold OMA.R_Erdos241_erdos_241_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos241.erdos_241.R1.H1
-- END Erdos241.erdos_241.R1

-- BEGIN Erdos241.erdos_241.variants.generalization.R1
section

-- Reduction Erdos241.erdos_241.variants.generalization.R1 of Erdős Problem 241 — generalization
-- Credit: @Sathy-21
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Bose–Chowla conjecture: split into the lower and the upper bound

The target says `f N r ~ N^(1/r)` for every `r ≥ 2`. It is split into its two halves, stated in the
same `(1 + o(1))` form the upstream file uses for `r = 3` (`erdos_241.variants.lower_bound`):

* `H1`, the lower bound `(1 + o(1)) N^(1/r) ≤ f N r`. This is known for every `r`: it follows from
  the Bose–Chowla construction [BoCh62] (`B_r` sets of size `q` modulo `q^r - 1` for prime powers
  `q`) together with a prime-gap argument to pass from `q^r` to all `N`.
* `H2`, the upper bound `f N r ≤ (1 + o(1)) N^(1/r)`. This is the open direction: for `r = 3` the
  best known constant is about `1.5155` (White 2024), not `1`.

`main` is the squeeze: `ε₁ v ≤ f - v ≤ ε₂ v` gives `|f - v| ≤ max |εᵢ| · v = o(v)`.
-/

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R1

open Filter Asymptotics

/-- Lower bound: for every `r ≥ 2`, `(1 + o(1)) N^(1/r) ≤ f N r`. -/
def H1 : Prop := ∀ r : ℕ, 2 ≤ r → ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
  ∀ᶠ N in atTop, (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / r) ≤ (Erdos241.f N r : ℝ)

/-- Upper bound: for every `r ≥ 2`, `f N r ≤ (1 + o(1)) N^(1/r)`. -/
def H2 : Prop := ∀ r : ℕ, 2 ≤ r → ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
  ∀ᶠ N in atTop, (Erdos241.f N r : ℝ) ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ) / r)
end OMA.R_Erdos241_erdos_241_variants_generalization_R1
end
-- STEP Erdos241.erdos_241.variants.generalization.R1.H1
example : OMA.R_Erdos241_erdos_241_variants_generalization_R1.H1 := by
  unfold OMA.R_Erdos241_erdos_241_variants_generalization_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos241.erdos_241.variants.generalization.R1.H1
-- END Erdos241.erdos_241.variants.generalization.R1

-- BEGIN Erdos244.erdos_244.R1
section

-- Reduction Erdos244.erdos_244.R1 of Erdős Problem 244
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Counting-Bound Lower-Density Reduction of Erdős Problem 244

Reduces Erdős Problem 244 (`∀ C > 1, 0 < { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) }.lowerDensity`)
into two exact, lossless components:
1. `H1`: **Finset-Counting & `liminf` Lower-Density Bridge** — bridges `Set.partialDensity` of
   `{ p + ⌊C ^ k⌋₊ | p.Prime }` to `Finset.range` filtered cardinality, establishes coboundedness
   via `Set.partialDensity_le_one`, and lifts an eventual linear counting bound
   `N ≤ K * ((Finset.range N).filter ...).card` into `0 < 1 / K ≤ lowerDensity`.
2. `H2`: **Finite-Range Counting Core** — eliminates `Set.lowerDensity`, `Filter.liminf`,
   `Set.partialDensity`, and `Set.ncard` completely: for every `C > 1`, there exist `K ≥ 1` and
   `N0` such that for all `N ≥ N0`,
   `N ≤ K * ((Finset.range N).filter (fun m => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card`.
-/

namespace OMA.R_Erdos244_erdos_244_R1

open scoped Classical

/-- Finset-counting and `liminf` lower-density bridge: an eventual linear counting lower bound on
`{m < N | ∃ p k, p.Prime ∧ p + ⌊C ^ k⌋₊ = m}` implies `Erdos244.erdos_244`. -/
def H1 : Prop :=
  (∀ C : ℝ, 1 < C → ∃ K N0 : ℕ, 1 ≤ K ∧ ∀ N : ℕ, N0 ≤ N →
    N ≤ K * ((Finset.range N).filter (fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card) →
  ∀ C > (1 : ℝ), 0 < { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) }.lowerDensity

/-- Finite-range counting core: for every `C > 1`, there exist `K ≥ 1` and `N0` such that for all
`N ≥ N0`, `N ≤ K * ((Finset.range N).filter (fun m => ∃ p k, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card`. -/
def H2 : Prop :=
  ∀ C : ℝ, 1 < C → ∃ K N0 : ℕ, 1 ≤ K ∧ ∀ N : ℕ, N0 ≤ N →
    N ≤ K * ((Finset.range N).filter (fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card
end OMA.R_Erdos244_erdos_244_R1
end
-- STEP Erdos244.erdos_244.R1.H1
example : OMA.R_Erdos244_erdos_244_R1.H1 := by
  unfold OMA.R_Erdos244_erdos_244_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos244.erdos_244.R1.H1
-- END Erdos244.erdos_244.R1

-- BEGIN Erdos25.erdos_25.R1
section

-- Reduction Erdos25.erdos_25.R1 of Erdős Problem 25
-- Credit: @Oceanswave

/-!
# Canonical-Residue (`ℕ`) & Cauchy-Completeness Reduction of Erdős Problem 25

Reduces Erdős Problem 25 (existence of the logarithmic density for every size-dependent congruence
sieve `{x | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i])}`) into two exact,
lossless components:
1. `H1`: **`ℤ`-to-`ℕ` Canonical-Residue & Cauchy-Completeness Bridge** — replaces each integer
   residue `seq_a i : ℤ` by `r i = (seq_a i % (seq_n i : ℤ)).toNat < seq_n i`, proves
   `((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) ↔ x % seq_n i = r i`, and lifts the reciprocal-precision
   Cauchy criterion on the logarithmic partial sums to `∃ d, Set.HasLogDensity ... d` via
   `cauchySeq_tendsto_of_complete`.
2. `H2`: **Canonical-`ℕ` Logarithmic-Density Cauchy Core** — eliminates `ℤ`, `ZMOD`, `∃ d`, and
   `Set.HasLogDensity` in favor of canonical residues `r i < seq_n i` and the Cauchy criterion.
-/

namespace OMA.R_Erdos25_erdos_25_R1

open Filter Finset Real Nat Set
open scoped Topology Classical

/-- Canonical-`ℕ`-residue and Cauchy-completeness bridge: the reciprocal-precision Cauchy criterion
for canonical-residue sieves implies `Erdos25.erdos_25`. -/
def H1 : Prop :=
  (∀ (seq_n r : ℕ → ℕ), (∀ i, 0 < seq_n i) → StrictMono seq_n → (∀ i, r i < seq_n i) →
    ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      |(∑ k ∈ (Finset.Iic m).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
          (k : ℝ)⁻¹ / Real.log m) -
        (∑ k ∈ (Finset.Iic n).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
          (k : ℝ)⁻¹ / Real.log n)| ≤ 1 / (K : ℝ)) →
  ∀ (seq_n : ℕ → ℕ) (seq_a : ℕ → ℤ), (∀ i, 0 < seq_n i) → StrictMono seq_n →
    ∃ d, Set.HasLogDensity
      { x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) } d

/-- Canonical-`ℕ` logarithmic-density Cauchy core: for every strictly increasing positive sequence
`seq_n` and canonical residues `r i < seq_n i`, the logarithmic partial sums of
`{x | ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i}` form a Cauchy sequence. -/
def H2 : Prop :=
  ∀ (seq_n r : ℕ → ℕ), (∀ i, 0 < seq_n i) → StrictMono seq_n → (∀ i, r i < seq_n i) →
    ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      |(∑ k ∈ (Finset.Iic m).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
          (k : ℝ)⁻¹ / Real.log m) -
        (∑ k ∈ (Finset.Iic n).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
          (k : ℝ)⁻¹ / Real.log n)| ≤ 1 / (K : ℝ)
end OMA.R_Erdos25_erdos_25_R1
end
-- STEP Erdos25.erdos_25.R1.H1
example : OMA.R_Erdos25_erdos_25_R1.H1 := by
  unfold OMA.R_Erdos25_erdos_25_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos25.erdos_25.R1.H1
-- END Erdos25.erdos_25.R1

-- BEGIN Erdos261.erdos_261.parts.ii.R1
section

-- Reduction Erdos261.erdos_261.parts.ii.R1 of Erdős Problem 261 — ii
-- Credit: @JamesSlash
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 261 (ii) as one deterministic integer orbit

For `n > 0`, every representation `n / 2^n = ∑ a / 2^a` with at least two distinct terms uses only
`a > n` (since `a / 2^a` is decreasing). Decide the integers `ℓ = n+1, n+2, …` one at a time and
keep the scaled residual `ρ = 2^ℓ · (n / 2^n - ∑_{taken a < ℓ} a / 2^a)`, an integer, starting
from `ρ = 2n` at `ℓ = n+1`. Taking `ℓ` sends `ρ ↦ 2(ρ - ℓ)`, skipping it sends `ρ ↦ 2ρ`; the
representation is finished when `ρ = ℓ` and `ℓ` is taken.

With `c = ρ - ℓ - 1` the moves are `c ↦ 2c ∓ ℓ`, and `|c|` evolves by `a ↦ |2a - ℓ|` whatever
the choices (a choice exists only when `c ∈ {-1, 0, 1}`). The map below fixes the canonical
choice: take `ℓ` exactly when `ρ > ℓ + 1`.

* `H1` (open): for every `n > 0` the canonical orbit started at `(n + 1, 2n)` reaches a state
  `(m, m)` after at least one step. Checked by computer for every `n ≤ 10000` (the worst case is
  `n = 10`, which needs 55317 steps), in line with Tengely–Ulas–Zygadło.
* `H2` (bookkeeping, provable): such a hit gives a representation: the levels taken along the way
  together with `m` itself. The invariant is `n / 2^n = ∑_{taken} a / 2^a + ρ / 2^ℓ`, and there are
  at least two terms because `n / 2^n ≠ m / 2^m` for `m ≥ n + 2`.
-/

namespace OMA.R_Erdos261_erdos_261_parts_ii_R1

/-- The canonical residual orbit of `n / 2^n` reaches the take-and-finish state `ρ = ℓ`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ j : ℕ, 0 < j ∧
    ((fun p : ℕ × ℕ => (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2))^[j]
      (n + 1, 2 * n)).2 = n + 1 + j

/-- A hit of the canonical residual orbit yields a representation with at least two terms. -/
def H2 : Prop := ∀ n j : ℕ, 0 < n → 0 < j →
    ((fun p : ℕ × ℕ => (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2))^[j]
      (n + 1, 2 * n)).2 = n + 1 + j → Erdos261.Erdos261Prop n
end OMA.R_Erdos261_erdos_261_parts_ii_R1
end
-- STEP Erdos261.erdos_261.parts.ii.R1.H2
example : OMA.R_Erdos261_erdos_261_parts_ii_R1.H2 := by
  unfold OMA.R_Erdos261_erdos_261_parts_ii_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos261.erdos_261.parts.ii.R1.H2
-- END Erdos261.erdos_261.parts.ii.R1

-- BEGIN Erdos261.erdos_261.parts.iii.R1
section

-- Reduction Erdos261.erdos_261.parts.iii.R1 of Erdős Problem 261 — iii
-- Credit: @JamesSlash
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 261 (iii) for `x = 1` as the zeros of one integer orbit

Build a representation `1 = ∑ a / 2^a` greedily level by level: at level `ℓ` keep the scaled
residual `ρ = 2^ℓ · (1 - ∑_{taken a < ℓ} a / 2^a)`, starting from `ρ = 2` at `ℓ = 1`. Taking `ℓ`
sends `ρ ↦ 2(ρ - ℓ)`, skipping it sends `ρ ↦ 2ρ`, and a path is an infinite representation exactly
when `0 ≤ ρ ≤ 2ℓ + 2` (the scaled tail `∑_{a ≥ ℓ} a / 2^(a - ℓ)`) at every level.

With `c = ρ - ℓ - 1` both moves read `c ↦ 2c ∓ ℓ`, and along every path that never stops (take when
`c ≥ 1`, skip when `c ≤ -1`) the value `|c|` follows the same deterministic orbit
`a ↦ |2a - ℓ|`. A genuine choice exists exactly at the zeros `c = 0` (take or skip `ℓ`; both
continue forever, and the two branches differ in whether `ℓ` is used). The map below is the
canonical path (take `ℓ` exactly when `ρ > ℓ + 1`); its zeros are the states `ρ = ℓ + 1`, at
`ℓ = 1, 3, 79, 235, 431, 1503, 2943, 6059, 6619, 18911, 54223, 302467995, 1772665631,
2148845167, …` (checked up to `ℓ = 4·10^9`, about `0.6 · ln ℓ` of them below `ℓ`).

* `H1` (open): the canonical orbit has infinitely many zeros.
* `H2` (combinatorial bookkeeping, provable): infinitely many zeros give an injective family, indexed
  by binary sequences, of infinite sets `A ⊆ {1, 2, …}` with `∑_{a ∈ A} a / 2^a = 1`: the sequence
  picks take/skip at the successive zeros. The residual stays positive (so `A` is infinite) and below
  the tail `(2ℓ + 2) / 2^ℓ → 0` (so the sum is `1`); the first differing zero is in one set only.
* `H3` (analytic bookkeeping, provable, independent of the orbit): such a family gives `2^ℵ₀`
  representations in the sense of `Erdos261InfiniteRepresentation 1`: enumerate each set increasingly;
  the series converges in `ℝ` to the rational `1`, hence also in `ℚ`.
-/

open scoped Cardinal

namespace OMA.R_Erdos261_erdos_261_parts_iii_R1

/-- The canonical residual orbit of `1` returns to the branching state `ρ = ℓ + 1` infinitely
often (the state after `j` steps is at level `ℓ = j + 1`). -/
def H1 : Prop :=
  {j : ℕ | ((fun p : ℕ × ℕ => (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2))^[j]
      (1, 2)).2 = j + 2}.Infinite

/-- Infinitely many branching states give continuum many sets of positive integers with
`∑_{a ∈ A} a / 2^a = 1`. -/
def H2 : Prop :=
  {j : ℕ | ((fun p : ℕ × ℕ => (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2))^[j]
      (1, 2)).2 = j + 2}.Infinite →
    ∃ A : (ℕ → Bool) → Set ℕ, Function.Injective A ∧ ∀ b, (A b).Infinite ∧ (∀ a ∈ A b, 1 ≤ a) ∧
      HasSum ((A b).indicator (fun a : ℕ => (a : ℝ) / 2 ^ a)) 1

/-- An injective family of such sets yields continuum many representations of `1`. -/
def H3 : Prop :=
  (∃ A : (ℕ → Bool) → Set ℕ, Function.Injective A ∧ ∀ b, (A b).Infinite ∧ (∀ a ∈ A b, 1 ≤ a) ∧
      HasSum ((A b).indicator (fun a : ℕ => (a : ℝ) / 2 ^ a)) 1) →
    𝔠 ≤ #{a : ℕ → ℕ | Erdos261.Erdos261InfiniteRepresentation 1 a}
end OMA.R_Erdos261_erdos_261_parts_iii_R1
end
-- STEP Erdos261.erdos_261.parts.iii.R1.H2
example : OMA.R_Erdos261_erdos_261_parts_iii_R1.H2 := by
  unfold OMA.R_Erdos261_erdos_261_parts_iii_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos261.erdos_261.parts.iii.R1.H2
-- STEP Erdos261.erdos_261.parts.iii.R1.H3
example : OMA.R_Erdos261_erdos_261_parts_iii_R1.H3 := by
  unfold OMA.R_Erdos261_erdos_261_parts_iii_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos261.erdos_261.parts.iii.R1.H3
-- END Erdos261.erdos_261.parts.iii.R1

-- BEGIN Erdos264.erdos_264.parts.ii.R1
section

-- Reduction Erdos264.erdos_264.parts.ii.R1 of Erdős Problem 264 (Part ii)
-- Credit: @Oceanswave

/-!
# Rational Tail-Shift & Positive-Denominator Reduction of Erdős Problem 264 (Part ii)

Reduces Erdős Problem 264(ii) (`IsIrrationalitySequence Nat.factorial`, i.e. irrationality of
`∑' n, 1 / (n! + b n)` for every bounded nonzero integer perturbation `b` with `n! + b n ≠ 0`) into
two exact, lossless components:
1. `H1`: **Summability & Rational Prefix-Splitting Bridge** — establishes absolute summability of
   `1 / (n! + b n)` by comparison with `2 / n!`, peels off the finite rational prefix `n < N0`
   where `|b n| ≤ B < N0!`, and reduces irrationality of the full series to the strictly positive
   tail series starting at `N0`.
2. `H2`: **Positive-Denominator Tail Irrationality Core** — irrationality of
   `∑' n, 1 / ((n + N0)! + b n)` whenever `1 ≤ B < N0!` and `0 < |b n| ≤ B` for all `n`.
-/

namespace OMA.R_Erdos264_erdos_264_parts_ii_R1

open scoped Classical

/-- Summability and rational prefix-splitting bridge: irrationality of every strictly-positive-denominator
tail Ahmes series `∑' n, 1 / ((n + N0)! + b n)` with `1 ≤ B < N0!` and `0 < |b n| ≤ B` implies
`Erdos264.IsIrrationalitySequence Nat.factorial`. -/
def H1 : Prop :=
  (∀ (B N0 : ℕ) (b : ℕ → ℤ),
    1 ≤ B → B < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))) →
  Erdos264.IsIrrationalitySequence Nat.factorial

/-- Positive-denominator tail irrationality core: for every `1 ≤ B < N0!` and every sequence
`b : ℕ → ℤ` with `0 < |b n| ≤ B`, the shifted series `∑' n, 1 / ((n + N0)! + b n)` is irrational. -/
def H2 : Prop :=
  ∀ (B N0 : ℕ) (b : ℕ → ℤ),
    1 ≤ B → B < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))
end OMA.R_Erdos264_erdos_264_parts_ii_R1
end
-- STEP Erdos264.erdos_264.parts.ii.R1.H1
example : OMA.R_Erdos264_erdos_264_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos264_erdos_264_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos264.erdos_264.parts.ii.R1.H1
-- END Erdos264.erdos_264.parts.ii.R1
