import Mathlib
import FormalConjectures.ErdosProblems.«1070»
import FormalConjectures.ErdosProblems.«1072»
import FormalConjectures.ErdosProblems.«1074»
import FormalConjectures.ErdosProblems.«107»
import FormalConjectures.ErdosProblems.«1081»
import FormalConjectures.ErdosProblems.«1084»
import FormalConjectures.ErdosProblems.«1087»
import FormalConjectures.ErdosProblems.«1088»
import FormalConjectures.ErdosProblems.«1093»
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option maxHeartbeats 40000

-- BEGIN Erdos107.erdos_107.R1
section

-- Reduction Erdos107.erdos_107.R1 of Erdős Problem 107
-- Credit: @ihateSAS
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős–Szekeres: the two inequalities behind `f n = 2 ^ (n - 2) + 1`

The conjecture is the exact value of the least `N` such that any `N` points in the plane, no
three collinear, contain the vertices of a convex `n`-gon.  An equality of natural numbers is
the conjunction of its two inequalities, and the two inequalities are proved by completely
different methods.

* `H1` is the **upper bound** `f n ≤ 2 ^ (n - 2) + 1`: every set of `2 ^ (n - 2) + 1` points in
  general position contains a convex `n`-gon.  This is the open direction (the Happy Ending
  theorem gives existence of *some* bound, not this one).
* `H2` is the **lower bound** `2 ^ (n - 2) + 1 ≤ f n`: the Erdős–Szekeres construction of
  `2 ^ (n - 2)` points in general position with no convex `n`-gon shows that no smaller number
  can work.

The reduction's content is the antisymmetry assembly `le_antisymm H1 H2`.
-/

namespace OMA.R_Erdos107_erdos_107_R1

/-- The upper bound on `f`: `2 ^ (n - 2) + 1` points in general position always contain a
convex `n`-gon.  This is the open direction of the conjecture. -/
def H1 : Prop :=
  ∀ n ≥ 3, Erdos107.f n ≤ 2 ^ (n - 2) + 1

/-- The lower bound on `f`: the Erdős–Szekeres construction gives `2 ^ (n - 2)` points in
general position with no convex `n`-gon, so `f n` is at least `2 ^ (n - 2) + 1`. -/
def H2 : Prop :=
  ∀ n ≥ 3, 2 ^ (n - 2) + 1 ≤ Erdos107.f n
end OMA.R_Erdos107_erdos_107_R1
end
-- STEP Erdos107.erdos_107.R1.H2
example : OMA.R_Erdos107_erdos_107_R1.H2 := by
  unfold OMA.R_Erdos107_erdos_107_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos107.erdos_107.R1.H2
-- END Erdos107.erdos_107.R1

-- ANC R Erdos107.erdos_107.R1.H1.R1
section

/-!
Reduce the sharp Erdős–Szekeres upper bound to two fixed finite sign problems
(five vertices selected from nine and six from seventeen), and the general
case from seven vertices onward. In the latter two steps the signs must come
from integer-coordinate points with strictly increasing horizontal coordinates
and nonzero orientation determinants. Simultaneous rational approximation
preserves the strict signs and clearing denominators gives the integer model.
Every subset of the preceding conjectured threshold size already contains
a polygon with one fewer vertex.

On an ordered quadruple, the four triple orientations change sign at most
once. When each end pair of signs agrees, supporting lines expose all four
vertices. Planar Carathéodory then gives convex independence of a set from
its four-point subsets. For five points the quadruple signs give a short
parity proof: each nonconvex quadruple has odd parity and every triple
occurs twice across all five quadruples.

The orientation approach follows Szekeres and Peters, ANZIAM Journal 48
(2006), 151–164. The separating-coordinate and noncollinearity calculations
are adapted from Genbox's accepted open-math-agents PR 1086.
-/

-- Credit: @zarnab222-dev

section

open Finset EuclideanGeometry
open scoped Classical EuclideanGeometry

namespace E107Order

private theorem planar_coordinates (X : Finset (ℝ^2)) :
    ∃ x y : (ℝ^2) →ₗ[ℝ] ℝ, Set.InjOn x (X : Set (ℝ^2)) ∧
      ∀ p q, x p = x q → y p = y q → p = q := by
  classical
  let bad := (X ×ˢ X).image fun uv : (ℝ^2) × (ℝ^2) =>
    (uv.2 0 - uv.1 0) / (uv.1 1 - uv.2 1)
  obtain ⟨t, ht⟩ := bad.exists_notMem
  let x : (ℝ^2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + t • EuclideanSpace.projₗ 1
  let y : (ℝ^2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
  have hjoint (p q : ℝ^2) (hx : x p = x q) (hy : y p = y q) : p = q := by
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 = q 1 at hy
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = q 0
      rw [hy] at hx
      exact add_right_cancel hx
    · exact hy
  refine ⟨x, y, ?_, hjoint⟩
  intro p hp q hq hx
  by_cases hy : y p = y q
  · exact hjoint p q hx hy
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 ≠ q 1 at hy
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    nlinarith only [hx]

private theorem orient_ne_in_image (X : Finset ℝ²)
    (hX : EuclideanGeometry.NonTrilinear (X : Set ℝ²))
    (x y : ℝ² →ₗ[ℝ] ℝ) (hjoint : ∀ p q, x p = x q → y p = y q → p = q) :
    ∀ a ∈ X.image (x.prod y), ∀ b ∈ X.image (x.prod y), ∀ c ∈ X.image (x.prod y),
      a.1 < b.1 → b.1 < c.1 → (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0 := by
  intro u hu v hv w hw hab hbc he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hw
  change x a < x b at hab
  change x b < x c at hbc
  change (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b) = 0 at he
  have hnab : a ≠ b := fun h => hab.ne (congrArg x h)
  have hnbc : b ≠ c := fun h => hbc.ne (congrArg x h)
  have hnac : a ≠ c := fun h => (hab.trans hbc).ne (congrArg x h)
  apply hX ha hb hc hnab hnbc hnac
  let r := (x b - x a) / (x c - x b)
  have hden := sub_ne_zero.mpr hbc.ne'
  have hxb : x b - x a = r * (x c - x b) := by
    dsimp [r]
    rw [div_mul_cancel₀ _ hden]
  have hyb : y b - y a = r * (y c - y b) := by
    dsimp [r]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hden).2
    linarith only [he]
  have hdiff : b - a = r • (c - b) := by
    apply hjoint
    · simpa only [map_sub, map_smul, smul_eq_mul] using hxb
    · simpa only [map_sub, map_smul, smul_eq_mul] using hyb
  apply (collinear_iff_of_mem (show b ∈ ({a, b, c} : Set ℝ²) by simp)).mpr
  refine ⟨c - b, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨-r, ?_⟩
    change _ = (-r) • (c - b) + b
    rw [neg_smul, ← hdiff]
    abel
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private theorem enumerate {N : ℕ} (P : Finset ℝ²) (size : P.card = N)
    (gp : NonTrilinear (P : Set ℝ²)) :
    ∃ (x y : ℝ² →ₗ[ℝ] ℝ) (p : Fin N ↪ ℝ²), (∀ i, p i ∈ P) ∧
      StrictMono (fun i => x (p i)) ∧
      ∀ i j k, i < j → j < k →
        (x (p j)-x (p i))*(y (p k)-y (p i)) -
        (y (p j)-y (p i))*(x (p k)-x (p i)) ≠ 0 := by
  classical
  obtain ⟨x,y,hx,hxy⟩ := planar_coordinates P
  let keys := P.image x
  have num : keys.card = N := (card_image_of_injOn hx).trans size
  let key := keys.orderIsoOfFin num
  have pre (i : Fin N) : ∃ v ∈ P, x v = (key i).val := mem_image.mp (key i).property
  choose pt member rep using pre
  have mono : StrictMono (fun i => x (pt i)) := by
    intro i j lt
    dsimp only
    rw [rep,rep]
    exact key.strictMono lt
  let p : Fin N ↪ ℝ² := ⟨pt, fun i j eq => mono.injective (congrArg x eq)⟩
  refine ⟨x,y,p,member,mono,?_⟩
  intro i j k hij hjk
  have nonzero := orient_ne_in_image P gp x y hxy
    _ (mem_image_of_mem (x.prod y) (member i)) _ (mem_image_of_mem (x.prod y) (member j))
    _ (mem_image_of_mem (x.prod y) (member k)) (mono hij) (mono hjk)
  change (x (p j)-x (p i))*(y (p k)-y (p j)) -
    (y (p j)-y (p i))*(x (p k)-x (p j)) ≠ 0 at nonzero
  intro h
  apply nonzero
  linarith only [h]

end E107Order

end

section

open EuclideanGeometry
open scoped EuclideanGeometry

namespace E107Signs

private theorem between_sign {u v w a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (eq : c*v=a*u+b*w) (same : 0<u ↔ 0<w) : 0<u ↔ 0<v := by
  by_cases h : 0<u
  · have hw := same.mp h
    have hv : 0<v := by
      by_contra! hv
      linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hv, mul_pos ha h, mul_pos hb hw]
    simp [h,hv]
  · have hw : w ≤ 0 := le_of_not_gt fun hw => h (same.mpr hw)
    have hv : ¬0<v := by
      intro hv
      linarith [mul_pos hc hv, mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt h),
        mul_nonpos_of_nonneg_of_nonpos hb.le hw]
    simp [h,hv]

/-- In each of the four three-element subsequences of the orientation signs, matching
outside signs force the same middle sign. -/
theorem signotope {P : Type*} (x y : P → ℝ) (D : P → P → P → ℝ) (deq : ∀ a b c, D a b c = (x b-x a)*(y c-y a) - (y b-y a)*(x c-x a)) (a b c d : P)
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d) :
    let A := 0 < D a b c
    let B := 0 < D a b d
    let C := 0 < D a c d
    let E := 0 < D b c d
    ((A ↔ C) → (A ↔ B)) ∧ ((A ↔ E) → (A ↔ B)) ∧
      ((A ↔ E) → (A ↔ C)) ∧ ((B ↔ E) → (B ↔ C)) := by
  dsimp only
  refine ⟨between_sign (a:=x d-x a) (b:=x b-x a) (c:=x c-x a) (by linarith) (by linarith) (by linarith) ?_,
    between_sign (a:=x d-x b) (b:=x b-x a) (c:=x c-x b) (by linarith) (by linarith) (by linarith) ?_,
    between_sign (a:=x d-x c) (b:=x c-x a) (c:=x c-x b) (by linarith) (by linarith) (by linarith) ?_,
    between_sign (a:=x d-x c) (b:=x d-x a) (c:=x d-x b) (by linarith) (by linarith) (by linarith) ?_⟩
  all_goals simp only [deq]; ring

private theorem boundary_extreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E →ₗ[ℝ] ℝ) (S : Set E) (u v : E) (hne : u ≠ v) (tie : F u = F v)
    (above : ∀ t ∈ S, t ≠ u → t ≠ v → F u < F t) :
    u ∉ convexHull ℝ (S \ {u}) := by
  let T := {t : E | F u < F t ∨ t = v}
  have cv : Convex ℝ T := by
    intro p hp q hq α β hα hβ hsum
    change F u < F p ∨ p = v at hp
    change F u < F q ∨ q = v at hq
    change F u < F (α • p + β • q) ∨ α • p + β • q = v
    rcases eq_or_lt_of_le hα with he | hα'
    · have ht : β=1 := by linarith
      simpa [← he, ht] using hq
    rcases eq_or_lt_of_le hβ with he | hβ'
    · have ht : α=1 := by linarith
      simpa [← he, ht] using hp
    have iden : α*F u + β*F u = F u := by rw [← add_mul,hsum,one_mul]
    simp only [map_add,map_smul,smul_eq_mul]
    rcases hp with hp | rfl <;> rcases hq with hq | rfl
    · exact Or.inl (by linarith [mul_lt_mul_of_pos_left hp hα', mul_lt_mul_of_pos_left hq hβ'])
    · exact Or.inl (by rw [← tie]; linarith [mul_lt_mul_of_pos_left hp hα'])
    · exact Or.inl (by rw [← tie]; linarith [mul_lt_mul_of_pos_left hq hβ'])
    · exact Or.inr (by rw [← add_smul,hsum,one_smul])
  have sub : S \ {u} ⊆ T := by
    intro t ht
    by_cases h : t=v
    · exact Or.inr h
    · exact Or.inl (above t ht.1 ht.2 h)
  intro h
  exact (convexHull_min sub cv h).elim (lt_irrefl _) hne

private theorem edge_extreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E →ₗ[ℝ] ℝ) (D : E → E → E → ℝ) (deq : ∀ a b c, D a b c = (x b-x a)*(y c-y a) - (y b-y a)*(x c-x a)) (S : Set E) (u v p q : E)
    (cover : ∀ t ∈ S, t=u ∨ t=v ∨ t=p ∨ t=q) (hne : u≠v)
    (hp : D u v p ≠ 0) (hq : D u v q ≠ 0)
    (same : 0<D u v p ↔ 0<D u v q) :
    u ∉ convexHull ℝ (S \ {u}) ∧ v ∉ convexHull ℝ (S \ {v}) := by
  let L : E →ₗ[ℝ] ℝ := (x v-x u) • y - (y v-y u) • x
  have val (t : E) : L t - L u = D u v t := by simp [L,deq]; ring
  have tie : L u = L v := by have h := val v; simp [deq] at h; linarith
  have oneSide : ∃ F : E →ₗ[ℝ] ℝ, F u = F v ∧ F u < F p ∧ F u < F q := by
    by_cases pos : 0 < D u v p
    · exact ⟨L,tie,by linarith [val p],by linarith [val q, same.mp pos]⟩
    · have hn := lt_of_le_of_ne (le_of_not_gt pos) hp
      have hn' := lt_of_le_of_ne (le_of_not_gt (fun h => pos (same.mpr h))) hq
      refine ⟨-L,by simp [tie], ?_, ?_⟩
      · simp only [LinearMap.neg_apply, neg_lt_neg_iff]
        linarith [val p]
      · simp only [LinearMap.neg_apply, neg_lt_neg_iff]
        linarith [val q]
  obtain ⟨F,he,hp',hq'⟩ := oneSide
  have side (t : E) (ht : t ∈ S) (nu : t≠u) (nv : t≠v) : F u < F t := by
    rcases cover t ht with h | h | h | h
    · exact (nu h).elim
    · exact (nv h).elim
    · simpa only [h] using hp'
    · simpa only [h] using hq'
  exact ⟨boundary_extreme F S u v hne he side, boundary_extreme F S v u hne.symm he.symm
    (fun t ht nv nu => he ▸ side t ht nu nv)⟩

/-- Two supporting lines through the first and last pairs expose all four vertices. -/
theorem convex_of_signs (x y : ℝ² →ₗ[ℝ] ℝ) (D : ℝ² → ℝ² → ℝ² → ℝ) (deq : ∀ a b c, D a b c = (x b-x a)*(y c-y a) - (y b-y a)*(x c-x a)) (a b c d : ℝ²) (hab : a≠b) (hcd : c≠d)
    (hA : D a b c ≠ 0) (hB : D a b d ≠ 0)
    (hC : D a c d ≠ 0) (hE : D b c d ≠ 0)
    (left : 0<D a b c ↔ 0<D a b d)
    (right : 0<D a c d ↔ 0<D b c d) :
    ConvexIndep ({a,b,c,d} : Set ℝ²) := by
  let S : Set ℝ² := {a,b,c,d}
  have cover (t : ℝ²) (ht : t∈S) : t=a ∨ t=b ∨ t=c ∨ t=d := by simpa [S] using ht
  have ab := edge_extreme x y D deq S a b c d cover hab hA hB left
  have cyc (t : ℝ²) : D c d t = D t c d := by simp only [deq]; ring
  have cd := edge_extreme x y D deq S c d a b (fun t ht => by rcases cover t ht with h|h|h|h <;> tauto)
    hcd (by rwa [cyc]) (by rwa [cyc]) (by simpa only [cyc] using right)
  intro t ht
  rcases cover t ht with rfl|rfl|rfl|rfl
  exacts [ab.1,ab.2,cd.1,cd.2]

end E107Signs

end

section

open EuclideanGeometry Finset
namespace E107Helly

theorem convexIndep_of_four_large (S : Finset ℝ²) (large : 4 ≤ S.card)
    (four : ∀ Q ⊆ S, Q.card = 4 → ConvexIndep (Q : Set ℝ²)) :
    ConvexIndep (S : Set ℝ²) := by
  classical
  intro p hp hull
  rw [convexHull_eq_union] at hull
  simp only [Set.mem_iUnion,exists_prop] at hull
  obtain ⟨T,sub,indep,contains⟩ := hull
  have bound : T.card ≤ 3 := by
    have h := indep.card_le_finrank_succ
    have d := (vectorSpan ℝ (Set.range ((↑) : T → ℝ²))).finrank_le
    rw [finrank_euclideanSpace_fin] at d
    simp only [Fintype.card_coe] at h
    omega
  have inside : insert p T ⊆ S := insert_subset hp (fun x hx => (sub hx).1)
  obtain ⟨Q,hQ,hQS,size⟩ := exists_subsuperset_card_eq inside
    ((card_insert_le p T).trans (by omega : T.card + 1 ≤ 4)) large
  apply four Q hQS size p (hQ (mem_insert_self ..))
  apply convexHull_mono _ contains
  intro y hy
  exact ⟨hQ (mem_insert_of_mem hy),(sub hy).2⟩

theorem convexIndep_of_four (S : Finset ℝ²) (gp : NonTrilinear (S : Set ℝ²))
    (four : ∀ Q ⊆ S, Q.card = 4 → ConvexIndep (Q : Set ℝ²)) :
    ConvexIndep (S : Set ℝ²) := by
  classical
  by_cases large : 4 ≤ S.card
  · exact convexIndep_of_four_large S large four
  intro p hp hull
  let T := S.erase p
  have few : T.card ≤ 2 := by dsimp [T]; rw [card_erase_of_mem hp]; omega
  have inHull : p ∈ convexHull ℝ (T : Set ℝ²) := by simpa only [T,coe_erase] using hull
  have outside : p ∉ T := notMem_erase _ _
  by_cases empty : T.card = 0
  · rw [card_eq_zero.mp empty] at inHull
    simpa only [coe_empty,convexHull_empty,Set.mem_empty_iff_false] using inHull
  by_cases one : T.card = 1
  · obtain ⟨b,eq⟩ := card_eq_one.mp one
    rw [eq,coe_singleton,convexHull_singleton,Set.mem_singleton_iff] at inHull
    exact outside (by simp [eq,inHull])
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp (show T.card = 2 by omega)
  have hb : b ∈ T := by simp [eq]
  have hc : c ∈ T := by simp [eq]
  have pb : p ≠ b := fun e => outside (e ▸ hb)
  have pc : p ≠ c := fun e => outside (e ▸ hc)
  have general := gp hp (mem_of_mem_erase hb) (mem_of_mem_erase hc) pb bc pc
  apply general
  have span : p ∈ affineSpan ℝ ({b,c} : Set ℝ²) := by
    apply convexHull_subset_affineSpan
    simpa only [eq,coe_insert,coe_singleton] using inHull
  exact (collinear_insert_iff_of_mem_affineSpan span).mpr (collinear_pair ℝ b c)

theorem polygon_of_four {P : Set ℝ²} {n : ℕ} (S : Finset ℝ²) (size : S.card = n)
    (sub : (S : Set ℝ²) ⊆ P) (gp : NonTrilinear P)
    (four : ∀ Q ⊆ S, Q.card = 4 → ConvexIndep (Q : Set ℝ²)) : HasConvexNGon n P :=
  ⟨S,size,sub,convexIndep_of_four S (Set.Triplewise.mono sub gp) four⟩

end E107Helly

end

section

open EuclideanGeometry Finset
namespace E107Image

theorem polygon_of_ordered_four {N n : ℕ} {P : Set ℝ²} (p : Fin N ↪ ℝ²)
    (T : Finset (Fin N)) (size : T.card = n) (inside : ∀ i ∈ T, p i ∈ P)
    (gp : NonTrilinear P)
    (four : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
      ConvexIndep ({p a,p b,p c,p d} : Set ℝ²)) : HasConvexNGon n P := by
  classical
  apply E107Helly.polygon_of_four (T.map p) (by simpa only [card_map] using size) _ gp
  · intro Q sub hQ
    let R := T.filter (fun i => p i ∈ Q)
    have imageR : R.map p = Q := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp (sub hx)
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    have sizeR : R.card = 4 := (card_map (s := R) p).symm.trans ((congrArg card imageR).trans hQ)
    let e := R.orderEmbOfFin sizeR
    have member (i : Fin 4) : e i ∈ T := (mem_filter.mp (R.orderEmbOfFin_mem sizeR i)).1
    have corners := four _ (member 0) _ (member 1) _ (member 2) _ (member 3)
      (e.strictMono (by decide : (0 : Fin 4)<1)) (e.strictMono (by decide : (1 : Fin 4)<2))
      (e.strictMono (by decide : (2 : Fin 4)<3))
    have listR : R = {e 0,e 1,e 2,e 3} := by
      calc
        R = univ.map e.toEmbedding := (R.map_orderEmbOfFin_univ sizeR).symm
        _ = _ := by
          rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
          simp
    have points : (Q : Set ℝ²) = {p (e 0),p (e 1),p (e 2),p (e 3)} := by
      calc
        (Q : Set ℝ²) = (R.map p : Set ℝ²) := congrArg (fun U : Finset ℝ² => (U : Set ℝ²)) imageR.symm
        _ = (({e 0,e 1,e 2,e 3} : Finset (Fin N)).map p : Set ℝ²) :=
          congrArg (fun U : Finset (Fin N) => (U.map p : Set ℝ²)) listR
        _ = _ := by simp
    exact points.symm ▸ corners
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact inside i hi

end E107Image

end

section

open Finset

namespace E107Parity

private theorem choose_four {N : ℕ} (col : Fin N → Fin N → Fin N → Bool)
    {a b c d : Fin N} (ab : a<b) (bc : b<c) (cd : c<d)
    (left : col a b c = col a b d) (right : col a c d = col b c d) :
    ∃ T : Finset (Fin N), T.card=4 ∧
      ∀ i∈T, ∀ j∈T, ∀ k∈T, ∀ l∈T, i<j → j<k → k<l →
        col i j k=col i j l ∧ col i k l=col j k l := by
  refine ⟨{a,b,c,d}, ?_, ?_⟩
  · simp [ab.ne,bc.ne,cd.ne,(ab.trans bc).ne,(bc.trans cd).ne,((ab.trans bc).trans cd).ne]
  · intro i hi j hj k hk l hl ij jk kl
    simp only [mem_insert,mem_singleton] at hi hj hk hl
    have h : i=a ∧ j=b ∧ k=c ∧ l=d := by omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨left,right⟩

private theorem odd_of_bad : ∀ A B C D : Bool,
    ((A=B ∧ B=C) ∨ (A=B ∧ C=D) ∨ (B=C ∧ C=D)) →
    ¬ (A=B ∧ C=D) → ((A.xor B).xor (C.xor D)) = true := by decide

private theorem parity : ∀ a b c d e f g h i j : Bool,
    ((a.xor b).xor (d.xor g)) = true →
    ((a.xor c).xor (e.xor h)) = true →
    ((b.xor c).xor (f.xor i)) = true →
    ((d.xor e).xor (f.xor j)) = true →
    ((g.xor h).xor (i.xor j)) = true → False := by decide +kernel

private theorem five (col : Fin 5 → Fin 5 → Fin 5 → Bool)
    (good : ∀ a b c d, a<b → b<c → c<d →
      ((col a b c=col a b d ∧ col a b d=col a c d) ∨
        (col a b c=col a b d ∧ col a c d=col b c d) ∨
        (col a b d=col a c d ∧ col a c d=col b c d))) :
    ∃ T : Finset (Fin 5), T.card=4 ∧
      ∀ i∈T, ∀ j∈T, ∀ k∈T, ∀ l∈T, i<j → j<k → k<l →
        col i j k=col i j l ∧ col i k l=col j k l := by
  by_contra fail
  have odd (a b c d : Fin 5) (ab : a<b) (bc : b<c) (cd : c<d) :
      (((col a b c).xor (col a b d)).xor ((col a c d).xor (col b c d))) = true := by
    apply odd_of_bad _ _ _ _ (good a b c d ab bc cd)
    exact fun h => fail (choose_four col ab bc cd h.1 h.2)
  exact parity _ _ _ _ _ _ _ _ _ _
    (odd 0 1 2 3 (by decide) (by decide) (by decide))
    (odd 0 1 2 4 (by decide) (by decide) (by decide))
    (odd 0 1 3 4 (by decide) (by decide) (by decide))
    (odd 0 2 3 4 (by decide) (by decide) (by decide))
    (odd 1 2 3 4 (by decide) (by decide) (by decide))

end E107Parity

end

section

open Filter Topology

namespace E107Rational

theorem rational_sign_realization {N : ℕ} (x y : Fin N → ℝ) (mono : StrictMono x)
    (nonzero : ∀ i j k : Fin N, i < j → j < k →
      (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i) ≠ 0) :
    ∃ u v : Fin N → ℚ, StrictMono u ∧ ∀ i j k : Fin N, i < j → j < k →
      let detQ := (u j - u i) * (v k - v i) - (v j - v i) * (u k - u i)
      detQ ≠ 0 ∧ (0 < detQ ↔
        0 < (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)) := by
  choose u _ _ hu using fun i => Real.exists_seq_rat_strictMono_tendsto (x i)
  choose v _ _ hv using fun i => Real.exists_seq_rat_strictMono_tendsto (y i)
  let d (i j k : Fin N) := (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
  let q (t : ℕ) (i j k : Fin N) :=
    (u j t - u i t) * (v k t - v i t) - (v j t - v i t) * (u k t - u i t)
  have limit (i j k : Fin N) : Tendsto (fun t => (q t i j k : ℝ)) atTop (𝓝 (d i j k)) := by
    simpa only [q, d, Rat.cast_sub, Rat.cast_mul] using
      (((hu j).sub (hu i)).mul ((hv k).sub (hv i))).sub
        (((hv j).sub (hv i)).mul ((hu k).sub (hu i)))
  have order : ∀ᶠ t in atTop, ∀ i j : Fin N, i < j → u i t < u j t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · filter_upwards [(hu i).eventually_lt (hu j) (mono hij)] with t ht _
      exact_mod_cast ht
    · exact Eventually.of_forall fun _ h => (hij h).elim
  have signs : ∀ᶠ t in atTop, ∀ i j k : Fin N, i < j → j < k →
      q t i j k ≠ 0 ∧ (0 < q t i j k ↔ 0 < d i j k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hij : i < j
    · by_cases hjk : j < k
      · have hn : d i j k ≠ 0 := nonzero i j k hij hjk
        rcases lt_or_gt_of_ne hn with neg | pos
        · filter_upwards [(limit i j k).eventually_lt tendsto_const_nhds neg] with t ht _ _
          have hq : q t i j k < 0 := by exact_mod_cast ht
          exact ⟨hq.ne, iff_of_false (not_lt_of_gt hq) (not_lt_of_gt neg)⟩
        · filter_upwards [tendsto_const_nhds.eventually_lt (limit i j k) pos] with t ht _ _
          have hq : 0 < q t i j k := by exact_mod_cast ht
          exact ⟨hq.ne', iff_of_true hq pos⟩
      · exact Eventually.of_forall fun _ _ h => (hjk h).elim
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨t, ht, hs⟩ := (order.and signs).exists
  exact ⟨fun i => u i t, fun i => v i t, fun _ _ h => ht _ _ h, hs⟩

end E107Rational

end

section

open Finset

namespace E107Integral

/-- A single positive scaling puts both coordinates of every point into the integers. -/
theorem clear_coordinates {N : ℕ} (u v : Fin N → ℚ) :
    ∃ s : ℕ, 0 < s ∧ ∃ x y : Fin N → ℤ,
      (∀ i, (x i:ℚ) = s*u i) ∧ (∀ i, (y i:ℚ) = s*v i) := by
  let d (i : Fin N) := (u i).den * (v i).den
  let s := ∏ i : Fin N, d i
  have hs : 0 < s := Finset.prod_pos (fun i _ => Nat.mul_pos (u i).den_pos (v i).den_pos)
  have prod_dvd (i : Fin N) : d i ∣ s := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have clear_one (q : ℚ) (h : q.den ∣ s) : ∃ z : ℤ, (z:ℚ) = s*q := by
    obtain ⟨k,hk⟩ := h
    refine ⟨(k:ℤ)*q.num, ?_⟩
    have hne : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have he : (q.num:ℚ) = q * q.den := (div_eq_iff hne).mp q.num_div_den
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, he]
    ring
  choose x hx using fun i => clear_one (u i) ((dvd_mul_right _ _).trans (prod_dvd i))
  choose y hy using fun i => clear_one (v i) ((dvd_mul_left _ _).trans (prod_dvd i))
  exact ⟨s,hs,x,y,hx,hy⟩

/-- Both vanishing and strict orientation of every triple survive denominator clearing. -/
theorem integral_sign_realization {N : ℕ} (u v : Fin N → ℚ) (hu : StrictMono u) :
    ∃ x y : Fin N → ℤ, StrictMono x ∧ ∀ i j k : Fin N,
      let I := (x j-x i)*(y k-y i) - (y j-y i)*(x k-x i)
      let R := (u j-u i)*(v k-v i) - (v j-v i)*(u k-u i)
      (I≠0 ↔ R≠0) ∧ (0<I ↔ 0<R) := by
  obtain ⟨s,hs,x,y,hx,hy⟩ := clear_coordinates u v
  have hp : (0:ℚ) < s := by exact_mod_cast hs
  refine ⟨x,y,?_,?_⟩
  · intro i j hij
    have h : (x i:ℚ) < (x j:ℚ) := by rw [hx,hx]; exact mul_lt_mul_of_pos_left (hu hij) hp
    exact_mod_cast h
  · intro i j k I R
    have eq : (I:ℚ) = (s:ℚ)^2 * R := by
      dsimp only [I,R]
      push_cast
      simp only [hx,hy]
      ring
    have pos : 0 < (s:ℚ)^2 := by positivity
    have nonzero : (I:ℚ) ≠ 0 ↔ R≠0 := by simp [eq, pos.ne']
    have same : (0:ℚ) < I ↔ 0<R := by rw [eq, mul_pos_iff_of_pos_left pos]
    exact ⟨by exact_mod_cast nonzero, by exact_mod_cast same⟩

end E107Integral

end

open Finset EuclideanGeometry
open scoped Classical EuclideanGeometry

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1

/-- The nine-point finite orientation problem for convex pentagons. -/
def H1 : Prop :=
  ∀ col : Fin 9 → Fin 9 → Fin 9 → Bool,
  let polygon (T : Finset (Fin 9)) : Prop := ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
    col a b c = col a b d ∧ col a c d = col b c d
  (∀ a b c d, a < b → b < c → c < d →
    ((col a b c = col a b d ∧ col a b d = col a c d) ∨
     (col a b c = col a b d ∧ col a c d = col b c d) ∨
     (col a b d = col a c d ∧ col a c d = col b c d))) →
  ∃ T, T.card = 5 ∧ polygon T

/-- The seventeen-point finite orientation problem for convex hexagons. Only
realizable signs for which every nine indices contain a pentagon are required. -/
def H2 : Prop :=
  ∀ col : Fin 17 → Fin 17 → Fin 17 → Bool,
  let polygon (T : Finset (Fin 17)) : Prop := ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
    col a b c = col a b d ∧ col a c d = col b c d
  (∀ a b c d, a < b → b < c → c < d →
    ((col a b c = col a b d ∧ col a b d = col a c d) ∨
     (col a b c = col a b d ∧ col a c d = col b c d) ∨
     (col a b d = col a c d ∧ col a c d = col b c d))) →
  (∃ x y : Fin 17 → ℤ, StrictMono x ∧
    ∀ i j k, i < j → j < k →
      let det := (x j-x i)*(y k-y i) - (y j-y i)*(x k-x i)
      det ≠ 0 ∧ col i j k = decide (0 < det)) →
  (∀ S : Finset (Fin 17), S.card = 9 →
    ∃ T ⊆ S, T.card = 5 ∧ polygon T) →
  ∃ T, T.card = 6 ∧ polygon T

/-- For n at least seven, every subset of the preceding critical size already
contains an (n-1)-gon. The signs must be realized by an increasing sequence
of integer horizontal coordinates and nonzero determinants. -/
def H3 : Prop := ∀ n : ℕ, 7 ≤ n →
  let N := 2^(n-2)+1
  ∀ col : Fin N → Fin N → Fin N → Bool,
  let polygon (T : Finset (Fin N)) : Prop := ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
    col a b c = col a b d ∧ col a c d = col b c d
  (∀ a b c d, a < b → b < c → c < d →
    ((col a b c = col a b d ∧ col a b d = col a c d) ∨
     (col a b c = col a b d ∧ col a c d = col b c d) ∨
     (col a b d = col a c d ∧ col a c d = col b c d))) →
  (∃ x y : Fin N → ℤ, StrictMono x ∧
    ∀ i j k, i < j → j < k →
      let det := (x j-x i)*(y k-y i) - (y j-y i)*(x k-x i)
      det ≠ 0 ∧ col i j k = decide (0 < det)) →
  (∀ S : Finset (Fin N), S.card = 2^(n-3)+1 →
    ∃ T ⊆ S, T.card = n-1 ∧ polygon T) →
  ∃ T, T.card = n ∧ polygon T

section

private theorem word {A B C D : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (g : ((A↔C) → (A↔B)) ∧ ((A↔D) → (A↔B)) ∧ ((A↔D) → (A↔C)) ∧ ((B↔D) → (B↔C))) :
    ((decide A=decide B ∧ decide B=decide C) ∨ (decide A=decide B ∧ decide C=decide D) ∨
      (decide B=decide C ∧ decide C=decide D)) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all
end 
end OMA.R_Erdos107_erdos_107_R1_H1_R1
end

-- BEGIN Erdos107.erdos_107.R1.H1.R1.H2.R1
section

/-!
Decompose the classical seventeen-point convex hexagon theorem into a geometric
change of coordinates and a finite problem about Boolean orientation signs.
The distinguished vertex labelled zero has positive orientations after the
projective normalization. Within a chosen six-set a different anchor, its
least vertex, suffices to check its ten anchored four-subsets.

Szekeres and Peters established the seventeen-point result by exhaustive
enumeration (ANZIAM Journal 48 (2006), 151–164). Filip Marić gave a SAT-based
formalization in Isabelle/HOL. The SAT approach to convex and empty hexagons is
also studied by Subercaseaux, Nawrocki, Gallicchio, Codel, Carneiro and Heule
(ITP 2024). This reduction uses the orientation encoding of the upstream
reduction by zarnab222-dev and gives an independent elementary parity argument.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1

private theorem separated (u v w z : Bool)
    (h : (u=v ∧ v=w) ∨ (u=v ∧ w=z) ∨ (v=w ∧ w=z)) :
    (u=v ∧ w=z) ↔ ((u.xor v).xor w).xor z=false := by
  revert h
  cases u <;> cases v <;> cases w <;> cases z <;> decide

private theorem five (p q r s t u a b c d : Bool) :
    let xor4 (v w x y : Bool) := ((v.xor w).xor x).xor y
    xor4 a b c d = xor4 (xor4 p q s a) (xor4 p r t b) (xor4 q r u c) (xor4 s t u d) := by
  dsimp only
  have cancel (u v : Bool) : u.xor (u.xor v)=v := by cases u <;> cases v <;> decide
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  simp only [cancel]

/-- Geometric normalization and transfer of four-point convexity under relabelling. -/
def H1 : Prop :=
  let C := Fin 17 → Fin 17 → Fin 17 → Bool
  let packet (o : C) : Prop := ∀ a b c d, a<b → b<c → c<d →
    (o a b c=o a b d ∧ o a b d=o a c d) ∨
    (o a b c=o a b d ∧ o a c d=o b c d) ∨
    (o a b d=o a c d ∧ o a c d=o b c d)
  let even (o : C) (a b c d : Fin 17) : Prop :=
    (((o a b c).xor (o a b d)).xor (o a c d)).xor (o b c d) = false
  let allEven (o : C) (T : Finset (Fin 17)) : Prop :=
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a<b → b<c → c<d → even o a b c d
  ∀ o : C,
    (∃ x y : Fin 17 → ℤ, StrictMono x ∧
      ∀ a b c, a<b → b<c →
        let D := (x b-x a)*(y c-y a)-(y b-y a)*(x c-x a)
        D≠0 ∧ o a b c=decide (0<D)) →
    ∃ g : C, ∃ π : Equiv.Perm (Fin 17), packet g ∧
      (∀ b c, 0<b → b<c → g 0 b c=true) ∧
      ∀ S : Finset (Fin 17), allEven g S → allEven o (S.map π.toEmbedding)

/-- A finite, coordinate-free search. Only ten anchored parity tests are required. -/
def H2 : Prop :=
  let C := Fin 17 → Fin 17 → Fin 17 → Bool
  let packet (o : C) : Prop := ∀ a b c d, a<b → b<c → c<d →
    (o a b c=o a b d ∧ o a b d=o a c d) ∨
    (o a b c=o a b d ∧ o a c d=o b c d) ∨
    (o a b d=o a c d ∧ o a c d=o b c d)
  let even (o : C) (a b c d : Fin 17) : Prop :=
    (((o a b c).xor (o a b d)).xor (o a c d)).xor (o b c d) = false
  ∀ g : C, packet g → (∀ b c, 0<b → b<c → g 0 b c=true) →
    ∃ S : Finset (Fin 17), S.card=6 ∧ ∃ v ∈ S, (∀ a ∈ S, v≤a) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, v<a → a<b → b<c → even g v a b c
end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1
end
-- STEP Erdos107.erdos_107.R1.H1.R1.H2.R1.H1
example : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos107.erdos_107.R1.H1.R1.H2.R1.H1
-- END Erdos107.erdos_107.R1.H1.R1.H2.R1

-- BEGIN Erdos1070.erdos_1070.parts.ii.R1
section

/-! A geometric averaging reduction for an independence ratio strictly below one quarter. -/

-- The finite dual certificate and the averaging method are due to Dúcz–Varga and
-- Matolcsi–Ruzsa–Varga–Zsámboki, arXiv:2606.28157 and arXiv:2311.10069.

-- Credit: @ysanatomic

namespace OMA.R_Erdos1070_erdos_1070_parts_ii_R1

open SimpleGraph BigOperators

private theorem complex_independent
    (h : ∀ n : ℕ, (n : ℝ) / 4 ≤ (Erdos1070.f n : ℝ)) :
    ∀ X : Finset ℂ, ∃ B ⊆ X, (X.card : ℝ) / 4 ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1 := by
  classical
  intro X
  let e := Complex.orthonormalBasisOneI.repr
  let Y := X.map e.toEquiv.toEmbedding
  let G := UnitDistancePlaneGraph (Y : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨D, hD⟩ := G.exists_isNIndepSet_indepNum
  let r : (Y : Set (EuclideanSpace ℝ (Fin 2))) ↪ ℂ :=
    ⟨fun v ↦ e.symm v.val, fun v w hvw ↦ Subtype.ext (e.symm.injective hvw)⟩
  refine ⟨D.map r, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (show y.val ∈ Y from y.property)
    convert hz using 1
    change e.symm y.val = z
    exact e.symm_apply_eq.mpr hzy.symm
  · rw [Finset.card_map, hD.card_eq]
    have hc : Y.card = X.card := Finset.card_map _
    rw [← hc]
    exact (h Y.card).trans (by exact_mod_cast Erdos1070.f_le Y)
  · intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    have hdist := e.symm.isometry.dist_eq v.val w.val
    change dist (e.symm v.val) (e.symm w.val) = 1 at hxy
    rw [hdist] at hxy
    have hne : v ≠ w := by
      intro eq
      subst w
      simp at hxy
    exact hD.isIndepSet hv hw hne hxy

/-- The G29 integer dual inequalities on independent subsets, with certified congruences. -/
def H1 : Prop := by
  classical
  exact ∃ p : Fin 29 → ℂ, ∃ C : List (ℤ × Finset (Fin 29) × Finset (Fin 29)),
    (∀ r ∈ C, ∃ a b : ℂ, ‖a‖ = 1 ∧
      (r.2.1.image (fun i ↦ a * p i + b) = r.2.2.image p ∨
        r.2.1.image (fun i ↦ a * (star (p i)) + b) = r.2.2.image p)) ∧
    ∃ D N : ℤ, 0 < D ∧ 4 * D < N ∧
    ∀ I : Finset (Fin 29), (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≠ 1) →
      N * (if 0 ∈ I then 1 else 0) ≤ D +
        (C.map fun r ↦ r.1 * ((if r.2.1 ⊆ I then 1 else 0) -
                                      (if r.2.2 ⊆ I then 1 else 0))).sum

/-- Approximate local moments of independent sets, if every finite complex geometry has
an independent subset of relative size at least one quarter. -/
def H2 : Prop := by
  classical
  exact ∀ (p : Fin 29 → ℂ) (C : List (ℤ × Finset (Fin 29) × Finset (Fin 29))),
    (∀ r ∈ C, ∃ a b : ℂ, ‖a‖ = 1 ∧
      (r.2.1.image (fun i ↦ a * p i + b) = r.2.2.image p ∨
        r.2.1.image (fun i ↦ a * (star (p i)) + b) = r.2.2.image p)) →
    (∀ X : Finset ℂ, ∃ B ⊆ X, (X.card : ℝ) / 4 ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1) →
    ∀ ε > (0 : ℝ), ∃ μ : Finset (Fin 29) → ℝ,
      (∀ I, 0 ≤ μ I) ∧ (∑ I, μ I) = 1 ∧
      (∀ I, ¬ (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≠ 1) → μ I = 0) ∧
      let moment := fun S : Finset (Fin 29) ↦ ∑ I, if S ⊆ I then μ I else 0
      1 / 4 - ε ≤ moment {0} ∧ ∀ r ∈ C, |moment r.2.1 - moment r.2.2| ≤ ε
end OMA.R_Erdos1070_erdos_1070_parts_ii_R1
end
-- STEP Erdos1070.erdos_1070.parts.ii.R1.H1
example : OMA.R_Erdos1070_erdos_1070_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos1070_erdos_1070_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1070.erdos_1070.parts.ii.R1.H1
-- STEP Erdos1070.erdos_1070.parts.ii.R1.H2
example : OMA.R_Erdos1070_erdos_1070_parts_ii_R1.H2 := by
  unfold OMA.R_Erdos1070_erdos_1070_parts_ii_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1070.erdos_1070.parts.ii.R1.H2
-- END Erdos1070.erdos_1070.parts.ii.R1

-- BEGIN Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki.R1
section

-- Reduction Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki.R1 of Erdős Problem 1070 — matolcsi ruzsa varga zsamboki
-- Credit: @hyprspacecoyote
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `f(n) ≤ (1/4 + o(1)) n` from the Matolcsi–Ruzsa–Varga–Zsámboki graphs

* `H1` is the construction of [MRVZ23]: for every `ε > 0` a finite unit distance graph in the plane
  with independence number at most `(1/4 + ε)` times its order (this is the upstream statement
  `erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki_graphs`).
* `H2` is subadditivity, `f(a + b) ≤ f(a) + f(b)`: place an `a`-point configuration and a
  `b`-point configuration far apart (no unit distances between them), as in the docstring of
  `erdos_1070.parts.i`.

Given the `k`-point set `X` of `H1` with `f(k) ≤ α(X) ≤ (1/4 + ε/2) k`, write `n = q k + r` with
`r < k`; then `f(n) ≤ q f(k) + f(r) ≤ (1/4 + ε/2) n + k ≤ (1/4 + ε) n` for `n ≥ 2k/ε`.
Everything except `H1` and `H2` is proved here.
-/

namespace OMA.R_Erdos1070_erdos_1070_variants_matolcsi_ruzsa_varga_zsamboki_R1

open Filter SimpleGraph

/-- [MRVZ23]: finite unit distance graphs with independence ratio at most `1/4 + ε`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∃ X : Finset (EuclideanSpace ℝ (Fin 2)), X.Nonempty ∧
    ((UnitDistancePlaneGraph (X : Set (EuclideanSpace ℝ (Fin 2)))).indepNum : ℝ) ≤
      (1 / 4 + ε) * X.card

/-- Subadditivity of `f`: two configurations placed far apart. -/
def H2 : Prop := ∀ a b : ℕ, Erdos1070.f (a + b) ≤ Erdos1070.f a + Erdos1070.f b

lemma f_le_self (r : ℕ) : Erdos1070.f r ≤ r := by
  classical
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t => !₂[(t : ℝ), 0]
  have hφ : Function.Injective φ := by
    intro a b h
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp [φ] at this
    exact_mod_cast this
  set X := (Finset.range r).image φ with hX
  have hcard : X.card = r := by
    rw [hX, Finset.card_image_of_injective _ hφ, Finset.card_range]
  have hf := Erdos1070.f_le X
  rw [hcard] at hf
  refine hf.trans ?_
  obtain ⟨s, hs⟩ :=
    (UnitDistancePlaneGraph (X : Set (EuclideanSpace ℝ (Fin 2)))).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  calc s.card ≤ Fintype.card (X : Set (EuclideanSpace ℝ (Fin 2))) := Finset.card_le_univ s
    _ = X.card := by simp
    _ = r := hcard

lemma f_mul_add (h2 : H2) (k : ℕ) : ∀ q r : ℕ,
    Erdos1070.f (q * k + r) ≤ q * Erdos1070.f k + Erdos1070.f r := by
  intro q r
  induction q with
  | zero => simp
  | succ q ih =>
    have : (q + 1) * k + r = k + (q * k + r) := by ring
    rw [this]
    calc Erdos1070.f (k + (q * k + r)) ≤ Erdos1070.f k + Erdos1070.f (q * k + r) := h2 _ _
      _ ≤ Erdos1070.f k + (q * Erdos1070.f k + Erdos1070.f r) := by omega
      _ = (q + 1) * Erdos1070.f k + Erdos1070.f r := by ring
end OMA.R_Erdos1070_erdos_1070_variants_matolcsi_ruzsa_varga_zsamboki_R1
end
-- STEP Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki.R1.H1
example : OMA.R_Erdos1070_erdos_1070_variants_matolcsi_ruzsa_varga_zsamboki_R1.H1 := by
  unfold OMA.R_Erdos1070_erdos_1070_variants_matolcsi_ruzsa_varga_zsamboki_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki.R1.H1
-- STEP Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki.R1.H2
example : OMA.R_Erdos1070_erdos_1070_variants_matolcsi_ruzsa_varga_zsamboki_R1.H2 := by
  unfold OMA.R_Erdos1070_erdos_1070_variants_matolcsi_ruzsa_varga_zsamboki_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki.R1.H2
-- END Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki.R1

-- BEGIN Erdos1072.erdos_1072.parts.ii.R1
section

-- Reduction Erdos1072.erdos_1072.parts.ii.R1 of Erdős Problem 1072 (Part ii)
-- Credit: @Oceanswave

/-!
# Relative-Prime-Density-1 Diagonalization Reduction of Erdős Problem 1072 (Part ii)

Reduces Erdős Problem 1072(ii) (`∃ P ⊆ Primes, P.HasDensity 1 Primes ∧ f p / p → 0` on `P`) into
two exact, lossless components via relative-density-1 diagonalization:
1. `H1`: **Pure-`ℕ` Relative-Prime-Density Diagonalization Bridge** — constructs a monotone
   threshold schedule `T : ℕ → ℕ`, block index `blk n = Nat.findGreatest (fun k => T k ≤ n) n`,
   and prime subset `P := {p | p.Prime ∧ blk p * f p ≤ p}`, proving `P.HasDensity 1 {p | p.Prime}`
   and `Tendsto (fun p => (f p / p : ℝ)) (atTop ⊓ 𝓟 P) (𝓝 0)` from relative-density-0 bounds on
   the exceptional prime sets `{p < N | p.Prime ∧ p < K * f p}`.
2. `H2`: **Pure-`ℕ` Exceptional-Prime Relative-Density-Zero Core** — eliminates `∃ P`,
   `Set.HasDensity`, `ℝ`, `Tendsto`, `Filter.inf`, and `Filter.principal`: for all `K, D ≥ 1`,
   eventually `D * #{p < N | p.Prime ∧ p < K * f p} ≤ #{p < N | p.Prime}`.
-/

namespace OMA.R_Erdos1072_erdos_1072_parts_ii_R1

open Nat Filter Finset Set
open scoped Topology Classical

/-- Pure-`ℕ` relative-prime-density diagonalization bridge: relative-density-0 bounds on every
exceptional prime set `{p < N | p.Prime ∧ p < K * f p}` imply `Erdos1072.erdos_1072.parts.ii`. -/
def H1 : Prop :=
  (∀ K D : ℕ, 1 ≤ K → 1 ≤ D → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    D * ((Finset.range N).filter (fun p => p.Prime ∧ p < K * Erdos1072.f p)).card ≤
      ((Finset.range N).filter Nat.Prime).card) →
  ∃ (P : Set ℕ), P ⊆ {p | p.Prime} ∧ P.HasDensity 1 {p | p.Prime} ∧
    Tendsto (fun p => (Erdos1072.f p / p : ℝ)) (atTop ⊓ principal P) (𝓝 0)

/-- Pure-`ℕ` exceptional-prime relative-density-zero core: for all `K, D ≥ 1`, for all
sufficiently large `N`, `D * #{p < N | p.Prime ∧ p < K * f p} ≤ #{p < N | p.Prime}`. -/
def H2 : Prop :=
  ∀ K D : ℕ, 1 ≤ K → 1 ≤ D → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    D * ((Finset.range N).filter (fun p => p.Prime ∧ p < K * Erdos1072.f p)).card ≤
      ((Finset.range N).filter Nat.Prime).card
end OMA.R_Erdos1072_erdos_1072_parts_ii_R1
end
-- STEP Erdos1072.erdos_1072.parts.ii.R1.H1
example : OMA.R_Erdos1072_erdos_1072_parts_ii_R1.H1 := by
  unfold OMA.R_Erdos1072_erdos_1072_parts_ii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1072.erdos_1072.parts.ii.R1.H1
-- END Erdos1072.erdos_1072.parts.ii.R1

-- BEGIN Erdos1074.erdos_1074.parts.i.R1
section

-- Reduction Erdos1074.erdos_1074.parts.i.R1 of Erdős Problem 1074 (Part i)
-- Credit: @Oceanswave

/-!
# 1-Lipschitz Quadratic-Subsequence Reduction of Erdős Problem 1074 (Part i)

Reduces Erdős Problem 1074(i) (`∃ c, Erdos1074.EHSNumbers.HasDensity c`) into two exact, lossless
components:
1. `H1`: **1-Lipschitz Count Monotonicity & Quadratic-Subsequence Bridge** — proves
   `cnt N ≤ cnt (N + 1) ≤ cnt N + 1` for `cnt N = ((Finset.range N).filter (· ∈ EHSNumbers)).card`,
   equates `EHSNumbers.partialDensity Set.univ N = (cnt N : ℝ) / N`, and squeezes `cnt N / N`
   between `cnt (k ^ 2) / (k ^ 2 + 2k)` and `cnt (k ^ 2) / k ^ 2 + 2 / k` (`k = Nat.sqrt N`).
2. `H2`: **Quadratic-Subsequence Density Limit Core** — existence of `c : ℝ` such that
   `(((Finset.range (k ^ 2)).filter (· ∈ Erdos1074.EHSNumbers)).card : ℝ) / ((k ^ 2 : ℕ) : ℝ) → c`.
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R1

open Filter
open scoped Topology Classical

/-- 1-Lipschitz count monotonicity and quadratic-subsequence bridge: convergence of the EHS
counting density along `N = k ^ 2` implies `Erdos1074.erdos_1074.parts.i`. -/
def H1 : Prop :=
  (∃ c : ℝ, Tendsto
    (fun k : ℕ =>
      (((Finset.range (k ^ 2)).filter (· ∈ Erdos1074.EHSNumbers)).card : ℝ) /
        ((k ^ 2 : ℕ) : ℝ))
    atTop (𝓝 c)) →
  ∃ c : ℝ, Erdos1074.EHSNumbers.HasDensity c

/-- Quadratic-subsequence density limit core: there exists `c : ℝ` such that the fraction of
EHS numbers in `{0, ..., k ^ 2 - 1}` converges to `c` as `k → ∞`. -/
def H2 : Prop :=
  ∃ c : ℝ, Tendsto
    (fun k : ℕ =>
      (((Finset.range (k ^ 2)).filter (· ∈ Erdos1074.EHSNumbers)).card : ℝ) /
        ((k ^ 2 : ℕ) : ℝ))
    atTop (𝓝 c)
end OMA.R_Erdos1074_erdos_1074_parts_i_R1
end
-- STEP Erdos1074.erdos_1074.parts.i.R1.H1
example : OMA.R_Erdos1074_erdos_1074_parts_i_R1.H1 := by
  unfold OMA.R_Erdos1074_erdos_1074_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1074.erdos_1074.parts.i.R1.H1
-- END Erdos1074.erdos_1074.parts.i.R1

-- BEGIN Erdos1074.erdos_1074.parts.iii.R1
section

-- Reduction Erdos1074.erdos_1074.parts.iii.R1 of Erdős Problem 1074 (Part iii)
-- Credit: @Oceanswave

/-!
# Cauchy-Completeness & `Finset`-Ratio Reduction of Erdős Problem 1074 (Part iii)

Reduces Erdős Problem 1074(iii) (`∃ c, Erdos1074.PillaiPrimes.HasDensity c {p | p.Prime}`) into
two exact, lossless components:
1. `H1`: **Cauchy-Completeness (`CompleteSpace ℝ`) & `Finset`-Ratio Bridge** — equates
   `PillaiPrimes.partialDensity {p | p.Prime} N` with the `Finset.range N` prime-ratio
   `#((range N).filter (· ∈ PillaiPrimes)) / #((range N).filter Nat.Prime)` (using
   `PillaiPrimes ⊆ {p | p.Prime}`), proves `CauchySeq` from countable reciprocal bounds `1 / K`,
   and extracts the limit `c : ℝ` via `cauchySeq_tendsto_of_complete`.
2. `H2`: **Reciprocal-Precision Cauchy Core** — eliminates `∃ c`, `Set.HasDensity`, `Set.ncard`,
   and `Tendsto`: for every `K ≥ 1`, eventually all pairs `m, n ≥ N` have Pillai-prime ratios
   within `1 / K`.
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_iii_R1

open Filter
open scoped Topology Classical

/-- Cauchy-completeness and `Finset`-ratio bridge: the reciprocal-precision Cauchy criterion for
the Pillai-prime ratio implies `Erdos1074.erdos_1074.parts.iii`. -/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    |(((Finset.range m).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range m).filter Nat.Prime).card : ℝ) -
      (((Finset.range n).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range n).filter Nat.Prime).card : ℝ)| ≤ 1 / (K : ℝ)) →
  ∃ c : ℝ, Erdos1074.PillaiPrimes.HasDensity c {p | p.Prime}

/-- Reciprocal-precision Cauchy core: for every `K ≥ 1`, there exists `N` such that for all
`m, n ≥ N`, the Pillai-prime relative counting ratios up to `m` and `n` differ by at most `1 / K`. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    |(((Finset.range m).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range m).filter Nat.Prime).card : ℝ) -
      (((Finset.range n).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range n).filter Nat.Prime).card : ℝ)| ≤ 1 / (K : ℝ)
end OMA.R_Erdos1074_erdos_1074_parts_iii_R1
end
-- STEP Erdos1074.erdos_1074.parts.iii.R1.H1
example : OMA.R_Erdos1074_erdos_1074_parts_iii_R1.H1 := by
  unfold OMA.R_Erdos1074_erdos_1074_parts_iii_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1074.erdos_1074.parts.iii.R1.H1
-- END Erdos1074.erdos_1074.parts.iii.R1

-- BEGIN Erdos1081.erdos_1081.R1
section

/-!
Odoni's negative answer is derived from the lower bound of Blomer and Granville
(Duke Math. J. 135 (2006), Theorem 2): A(x) is at least x / (log x)^α / (log log x)^C
with α = 1 - 2^(-1/3) < 1/2. If A(x) were asymptotic to c x / sqrt(log x), then
(log x)^(1/2 - α) / (log log x)^C would be bounded, and it is not: every positive
power of log x beats every power of log log x.
-/
open Filter Asymptotics

namespace OMA.R_Erdos1081_erdos_1081_R1

/-- The lower bound of Blomer and Granville. -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
  x / Real.log x ^ Erdos1081.alpha / Real.log (Real.log x) ^ C ≤ (Erdos1081.A x : ℝ)

/-- A positive power of log x eventually exceeds any power of log log x. -/
def H2 : Prop := ∀ a C : ℝ, 0 < a →
  Tendsto (fun x : ℝ => Real.log x ^ a / Real.log (Real.log x) ^ C) atTop atTop

theorem alpha_lt_half : Erdos1081.alpha < 1 / 2 := by
  have h : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 3) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  rw [Real.rpow_neg_one] at h
  unfold Erdos1081.alpha
  linarith
end OMA.R_Erdos1081_erdos_1081_R1
end
-- STEP Erdos1081.erdos_1081.R1.H2
example : OMA.R_Erdos1081_erdos_1081_R1.H2 := by
  unfold OMA.R_Erdos1081_erdos_1081_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1081.erdos_1081.R1.H2
-- END Erdos1081.erdos_1081.R1

-- BEGIN Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1
section

-- Reduction Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1 of Erdős Problem 1084 — triangular optimal d2
-- Credit: @marcusbuffett
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos1084_erdos_1084_variants_triangular_optimal_d2_R1

open scoped EuclideanGeometry
open Finset

-- Count integer coordinates in the three strips defining the regular hexagon.
def H1 : Prop :=
  ∀ n : ℕ, let interval := Finset.Icc (-(n : ℤ)) (n : ℤ)
    let patch := (interval ×ˢ interval).filter fun p => p.1 + p.2 ∈ interval
    patch.card = 3*n^2 + 3*n + 1

-- Count the nearest-neighbour contacts in the same patch.
def H2 : Prop :=
  ∀ n : ℕ, let interval := Finset.Icc (-(n : ℤ)) (n : ℤ)
    let patch := (interval ×ˢ interval).filter fun p => p.1 + p.2 ∈ interval
    let point (p : ℤ × ℤ) : ℝ² :=
      !₂[(p.1 : ℝ) + (p.2 : ℝ)/2, Real.sqrt 3 * (p.2 : ℝ)/2]
    9*n^2 + 3*n ≤ unitDistNum (patch.image point)

-- Harborth's squared deficit inequality for planar contact graphs.
def H3 : Prop :=
  ∀ S : Finset ℝ², Metric.IsSeparated' 1 (S : Set ℝ²) →
    12*S.card ≤ (3*S.card - unitDistNum S)^2 + 3

-- The lattice norm estimate follows the hexagonal lattice argument in
-- the repository's proof of the hexagonal lower bound for Erdős 232.
lemma int_key (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : (4 : ℤ) ≤ (2 * x + y) ^ 2 + 3 * y ^ 2 := by
  have hsq : ∀ n : ℤ, n ≠ 0 → (1 : ℤ) ≤ n ^ 2 := by
    intro n hn
    by_cases h1 : (1 : ℤ) ≤ n
    · nlinarith
    · have h2 : n ≤ -1 := by omega
      nlinarith
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    simp only [add_zero]
    rcases h with hx | hx
    · have := hsq x hx
      nlinarith
    · exact absurd rfl hx
  · have hy1 := hsq y hy
    rcases eq_or_ne (2 * x + y) 0 with hm | hm
    · have hx0 : x ≠ 0 := by rintro rfl; omega
      have hx1 := hsq x hx0
      have hyy : y = -2 * x := by omega
      rw [hyy]
      nlinarith
    · have hm1 := hsq (2 * x + y) hm
      nlinarith

lemma real_key (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) :
    (4 : ℝ) ≤ (2 * (x : ℝ) + (y : ℝ)) ^ 2 + 3 * (y : ℝ) ^ 2 := by
  have h' := int_key x y h
  have h'' : ((4 : ℤ) : ℝ) ≤ (((2 * x + y) ^ 2 + 3 * y ^ 2 : ℤ) : ℝ) := by exact_mod_cast h'
  push_cast at h''
  linarith


lemma lattice_sep (p q : ℤ × ℤ) (hne : p ≠ q) :
    let point (r : ℤ × ℤ) : ℝ² :=
      !₂[(r.1 : ℝ) + (r.2 : ℝ)/2, Real.sqrt 3 * (r.2 : ℝ)/2]
    1 ≤ dist (point p) (point q) := by
  intro point
  have hd : p.1-q.1 ≠ 0 ∨ p.2-q.2 ≠ 0 := by
    by_contra! h
    exact hne (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  have h := real_key _ _ hd
  push_cast at h
  have hid : 4 * ‖point p - point q‖^2 =
      (2*((p.1 : ℝ)-q.1) + ((p.2 : ℝ)-q.2))^2 + 3*((p.2 : ℝ)-q.2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change 4 * (((p.1 : ℝ) + p.2/2 - (q.1 + q.2/2))^2 +
      (Real.sqrt 3*p.2/2 - Real.sqrt 3*q.2/2)^2) = _
    ring_nf
    norm_num [Real.sq_sqrt] <;> ring
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (point p - point q)]
end OMA.R_Erdos1084_erdos_1084_variants_triangular_optimal_d2_R1
end
-- STEP Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1.H1
example : OMA.R_Erdos1084_erdos_1084_variants_triangular_optimal_d2_R1.H1 := by
  unfold OMA.R_Erdos1084_erdos_1084_variants_triangular_optimal_d2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1.H1
-- STEP Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1.H2
example : OMA.R_Erdos1084_erdos_1084_variants_triangular_optimal_d2_R1.H2 := by
  unfold OMA.R_Erdos1084_erdos_1084_variants_triangular_optimal_d2_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1.H2
-- STEP Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1.H3
example : OMA.R_Erdos1084_erdos_1084_variants_triangular_optimal_d2_R1.H3 := by
  unfold OMA.R_Erdos1084_erdos_1084_variants_triangular_optimal_d2_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1.H3
-- END Erdos1084.erdos_1084.variants.triangular_optimal_d2.R1

-- BEGIN Erdos1087.erdos_1087.R1
section
/-! Erdős 1087 split at exponent one half.

The classical Erdős–Purdy bound (1971) gives `f n ≪ n ^ (7 / 2)`, which settles every exponent
`3 + ε` with `ε ≥ 1 / 2` (H1). The open part of the problem is the range `0 < ε < 1 / 2` (H2).
This is a classical case, not progress on the conjecture. -/
namespace OMA.R_Erdos1087_erdos_1087_R1
open Filter Asymptotics Erdos1087

/-- Erdős–Purdy range: the degenerate quadruple count is `O(n ^ (3 + ε))` for every `ε ≥ 1 / 2`. -/
def H1 : Prop := ∀ ε : ℝ, 1 / 2 ≤ ε →
  (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)

/-- The open range `0 < ε < 1 / 2`. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)
end OMA.R_Erdos1087_erdos_1087_R1
end
-- STEP Erdos1087.erdos_1087.R1.H1
example : OMA.R_Erdos1087_erdos_1087_R1.H1 := by
  unfold OMA.R_Erdos1087_erdos_1087_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1087.erdos_1087.R1.H1
-- END Erdos1087.erdos_1087.R1

-- BEGIN Erdos1088.f_isLeast.R1
section

-- Credit: @steveDOTdigital
namespace OMA.R_Erdos1088_f_isLeast_R1

open Erdos1088 Finset
open scoped EuclideanGeometry

-- Repeated coordinatewise monotone subsequence extraction yields an ordered chain.
def H1 : Prop :=
  ∀ d k : ℕ, ∃ m ≥ k, ∀ S : Finset (ℝ^d), S.card = m →
    ∃ p : Fin k ↪ (ℝ^d), (∀ i, p i ∈ S) ∧
      (∀ i j l : Fin k, i < j → j < l →
      dist (p i) (p j) < dist (p i) (p l) ∧ dist (p j) (p l) < dist (p i) (p l))

-- Along a chain, new edges at a fixed vertex have strictly increasing lengths.
-- Each previous length therefore excludes at most one candidate per vertex.
def H2 : Prop :=
  ∀ n : ℕ, ∃ k ≥ n, ∀ (d : ℕ) (p : Fin k ↪ (ℝ^d)),
    (∀ i j l : Fin k, i < j → j < l →
      dist (p i) (p j) < dist (p i) (p l) ∧ dist (p j) (p l) < dist (p i) (p l)) →
    HasSubsetWithDistinctDistances n (Finset.univ.map p)
end OMA.R_Erdos1088_f_isLeast_R1
end
-- STEP Erdos1088.f_isLeast.R1.H1
example : OMA.R_Erdos1088_f_isLeast_R1.H1 := by
  unfold OMA.R_Erdos1088_f_isLeast_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1088.f_isLeast.R1.H1
-- STEP Erdos1088.f_isLeast.R1.H2
example : OMA.R_Erdos1088_f_isLeast_R1.H2 := by
  unfold OMA.R_Erdos1088_f_isLeast_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1088.f_isLeast.R1.H2
-- END Erdos1088.f_isLeast.R1

-- BEGIN Erdos1093.erdos_1093.parts.i.R1
section

-- Reduction Erdos1093.erdos_1093.parts.i.R1 of Erdős Problem 1093 — i
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Unique-smooth-index pure-ℕ reduction of Erdős Problem 1093 (i)

For `2 * k ≤ n`, every integer `n - i` (`0 ≤ i < k`) is positive (`≥ k + 1 ≥ 1`), so
`n - i ∈ Nat.smoothNumbers (k + 1)` holds iff every prime divisor of `n - i` is at most `k`.
Hence `deficiency n k = 1` is equivalent to `1 ≤ k` together with a unique index `i₀ < k` such
that `n - i₀` is `k`-smooth while every other `i < k` (`i ≠ i₀`) has a prime divisor `p > k` of
`n - i`. Expressing infinitude of the pair set via unbounded `k + n` eliminates `deficiency`,
`Nat.smoothNumbers`, `Set.Infinite`, and `ℕ × ℕ` completely.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_i_R1

/-- Bridge: `deficiency n k = 1` unpacking via singleton filter cardinality and unbounded `k + n`
infinitude reduce `Erdos1093.erdos_1093.parts.i` to pure-`ℕ` prime-divisor arithmetic. -/
def H1 : Prop :=
  (∀ B : ℕ, ∃ k n i₀ : ℕ, B ≤ k + n ∧ 1 ≤ k ∧ 2 * k ≤ n ∧ i₀ < k ∧
    (∀ p : ℕ, p.Prime → p ∣ (n - i₀) → p ≤ k) ∧
    (∀ i : ℕ, i < k → i ≠ i₀ → ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n - i)) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → k < p)) →
  {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ Erdos1093.deficiency n k = 1 ∧
    ∀ p, p.Prime → (p ∣ Nat.choose n k) → k < p}.Infinite

/-- Open core: for every `B : ℕ`, there exist `k ≥ 1`, `n ≥ 2k` with `k + n ≥ B`, and a unique
index `i₀ < k` such that `n - i₀` is `k`-smooth, every other `n - i` (`i < k, i ≠ i₀`) has a
prime divisor `> k`, and every prime dividing `Nat.choose n k` exceeds `k`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k n i₀ : ℕ, B ≤ k + n ∧ 1 ≤ k ∧ 2 * k ≤ n ∧ i₀ < k ∧
    (∀ p : ℕ, p.Prime → p ∣ (n - i₀) → p ≤ k) ∧
    (∀ i : ℕ, i < k → i ≠ i₀ → ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n - i)) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → k < p)
end OMA.R_Erdos1093_erdos_1093_parts_i_R1
end
-- STEP Erdos1093.erdos_1093.parts.i.R1.H1
example : OMA.R_Erdos1093_erdos_1093_parts_i_R1.H1 := by
  unfold OMA.R_Erdos1093_erdos_1093_parts_i_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos1093.erdos_1093.parts.i.R1.H1
-- END Erdos1093.erdos_1093.parts.i.R1
