import Mathlib
import FormalConjectures.ErdosProblems.«151»
import FormalConjectures.ErdosProblems.«155»
import FormalConjectures.ErdosProblems.«158»
import FormalConjectures.ErdosProblems.«161»
import FormalConjectures.ErdosProblems.«162»
import FormalConjectures.ErdosProblems.«165»
import FormalConjectures.ErdosProblems.«170»
import FormalConjectures.ErdosProblems.«173»
import FormalConjectures.ErdosProblems.«17»
set_option maxHeartbeats 40000

-- ANC R Erdos151.erdos_151.variants.cliqueFree_four.R2
section

/-!
The edge count is local to each edge. A hypergraph whose edges are the
triangles of G admits a red-blue coloring when every graph edge belongs
to at most two triangles. This reduces the clique transversal bound
to an independence bound in a triangle-free graph.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2

/-- Isolate the range where every triangle-free graph has guaranteed
independence number at most nine. -/
def H1 : Prop :=
  ∀ n, Erdos151.H n ≤ 9 → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- The remaining graphs have no sufficiently large neighborhood and have
an edge in at least three triangles. -/
def H2 : Prop :=
  ∀ n, 10 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

section Proof

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

private theorem no_third (T : Finset ι) (E : ι → Finset α)
    (hDegree : ∀ x, (T.filter (fun t => x ∈ E t)).card ≤ 2)
    {t u v : ι} (ht : t ∈ T) (hu : u ∈ T) (hv : v ∈ T)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    {x : α} (hxt : x ∈ E t) (hxu : x ∈ E u) (hxv : x ∈ E v) : False := by
  have hSub : ({t,u,v} : Finset ι) ⊆ T.filter (fun t => x ∈ E t) := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨ht,hxt⟩
    · exact mem_filter.mpr ⟨hu,hxu⟩
    · exact mem_filter.mpr ⟨hv,hxv⟩
  have hh := (card_le_card hSub).trans (hDegree x)
  simp [htu,htv,huv] at hh

theorem red_blue (T : Finset ι) (E : ι → Finset α)
    (hSize : ∀ t ∈ T, (E t).card = 3)
    (hDegree : ∀ x, (T.filter (fun t => x ∈ E t)).card ≤ 2) :
    ∃ R : Finset α, ∀ t ∈ T, (∃ x ∈ E t, x ∈ R) ∧ (∃ y ∈ E t, y ∉ R) := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨t0,ht0⟩ := hT
    let V := T.biUnion E
    let Good := V.powerset.filter (fun R => ∀ t ∈ T, (E t ∩ R).card ≤ 1)
    have hEmpty : ∅ ∈ Good := by simp [Good]
    obtain ⟨R,hR,hMax⟩ := exists_max_image Good card ⟨∅,hEmpty⟩
    have hRSub : R ⊆ V := mem_powerset.mp (mem_filter.mp hR).1
    have hRGood : ∀ t ∈ T, (E t ∩ R).card ≤ 1 := (mem_filter.mp hR).2
    let U := T.filter (fun t => E t ∩ R = ∅)
    have hUT : U ⊆ T := filter_subset _ _
    have hU0 (t : ι) (ht : t ∈ U) : E t ∩ R = ∅ := (mem_filter.mp ht).2
    have hVx {x : α} {t : ι} (ht : t ∈ T) (hx : x ∈ E t) : x ∈ V :=
      mem_biUnion.mpr ⟨t,ht,hx⟩
    have hNonRed {x : α} {t : ι} (ht : t ∈ U) (hx : x ∈ E t) : x ∉ R := by
      intro hr
      have hmem := mem_inter.mpr ⟨hx,hr⟩
      rw [hU0 t ht] at hmem
      exact notMem_empty _ hmem
    have hNeedsRed {x : α} (hx : x ∈ V) (hxR : x ∉ R) :
        ∃ t ∈ T, t ∉ U ∧ x ∈ E t := by
      by_contra! hf
      have hNew : insert x R ∈ Good := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hRSub),?_⟩
        intro t ht
        by_cases he : x ∈ E t
        · have heq : E t ∩ insert x R = {x} := by
            ext y
            simp only [mem_inter,mem_insert,mem_singleton]
            constructor
            · rintro ⟨hy,rfl|hyR⟩
              · rfl
              · have hh : y ∈ E t ∩ R := mem_inter.mpr ⟨hy,hyR⟩
                rw [hU0 t (by by_contra hn; exact hf t ht hn he)] at hh
                exact (notMem_empty _ hh).elim
            · rintro rfl
              exact ⟨he,Or.inl rfl⟩
          rw [heq,card_singleton]
        · have heq : E t ∩ insert x R = E t ∩ R := by
            ext y
            simp only [mem_inter,mem_insert]
            grind
          rw [heq]
          exact hRGood t ht
      have hh := hMax _ hNew
      rw [card_insert_of_notMem hxR] at hh
      omega
    have hUDisjoint : (U : Set ι).PairwiseDisjoint E := by
      intro t ht u hu htu
      apply Finset.disjoint_left.mpr
      intro x hxt hxu
      obtain ⟨v,hv,hvU,hxv⟩ := hNeedsRed (hVx (hUT ht) hxt) (hNonRed ht hxt)
      exact no_third T E hDegree (hUT ht) (hUT hu) hv htu
        (fun he => hvU (he ▸ ht)) (fun he => hvU (he ▸ hu)) hxt hxu hxv
    let key (x : α) : ι :=
      if h : ∃ t ∈ T, t ∉ U ∧ x ∈ E t then h.choose else t0
    have hKey {t : ι} (ht : t ∈ U) {x : α} (hx : x ∈ E t) :
        key x ∈ T ∧ key x ∉ U ∧ x ∈ E (key x) := by
      have h := hNeedsRed (hVx (hUT ht) hx) (hNonRed ht hx)
      exact by simpa only [key,dif_pos h] using h.choose_spec
    have hKeyEq {t u : ι} (ht : t ∈ U) (hu : u ∈ T) (huU : u ∉ U)
        {x : α} (hx : x ∈ E t) (hxu : x ∈ E u) : key x = u := by
      obtain ⟨hk,hkU,hxk⟩ := hKey ht hx
      by_contra hne
      exact no_third T E hDegree (hUT ht) hk hu (fun he => hkU (he ▸ ht))
        (fun he => huU (he ▸ ht)) hne hx hxk hxu
    have hOtherCard {u : ι} (hu : u ∈ T) (huU : u ∉ U) : (E u \ R).card = 2 := by
      have hh := card_sdiff_add_card_inter (E u) R
      have hp : 0 < (E u ∩ R).card := card_pos.mpr (by
        apply nonempty_iff_ne_empty.mpr
        exact fun h => huU (mem_filter.mpr ⟨hu,h⟩))
      have hh' := hRGood u hu
      rw [hSize u hu] at hh
      omega
    let options (t : U) : Finset ι := (E t.val).image key
    have hHall : ∀ S : Finset U, S.card ≤ (S.biUnion options).card := by
      intro S
      let W := S.biUnion (fun t => E t.val)
      have hWsize : W.card = 3*S.card := by
        rw [card_biUnion (show (S : Set U).PairwiseDisjoint (fun t => E t.val) from by
          intro t ht u hu hn
          exact hUDisjoint t.property u.property (fun he => hn (Subtype.ext he)))]
        simp [fun t : U => hSize t.val (hUT t.property),mul_comm]
      have hOpts : S.biUnion options = W.image key := by
        ext u
        constructor
        · intro hu
          obtain ⟨t,ht,htu⟩ := mem_biUnion.mp hu
          obtain ⟨x,hx,rfl⟩ := mem_image.mp htu
          exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨t,ht,hx⟩,rfl⟩
        · intro hu
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
          obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨t,ht,mem_image_of_mem key hxt⟩
      have hFiber (u : ι) (hu : u ∈ W.image key) :
          (W.filter (fun x => key x = u)).card ≤ 2 := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
        have hk := hKey t.property hxt
        rw [← hOtherCard hk.1 hk.2.1]
        apply card_le_card
        intro y hy
        obtain ⟨hy,hey⟩ := mem_filter.mp hy
        obtain ⟨u,hu,hyu⟩ := mem_biUnion.mp hy
        exact mem_sdiff.mpr ⟨hey ▸ (hKey u.property hyu).2.2,hNonRed u.property hyu⟩
      have hcount : W.card ≤ 2*(W.image key).card := by
        rw [card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem key hx)]
        calc
          _ ≤ ∑ _u ∈ W.image key, 2 := sum_le_sum hFiber
          _ = _ := by simp [mul_comm]
      rw [hOpts]
      omega
    obtain ⟨f,hInj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective options).mp hHall
    let chosen (t : U) := (mem_image.mp (hf t)).choose
    have hChosen (t : U) : chosen t ∈ E t.val ∧ key (chosen t) = f t :=
      (mem_image.mp (hf t)).choose_spec
    let Add := univ.image chosen
    refine ⟨R ∪ Add,?_⟩
    intro t ht
    have hAtMost : (E t ∩ Add).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxT,hxA⟩ := mem_inter.mp hx
      obtain ⟨hyT,hyA⟩ := mem_inter.mp hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp hxA
      obtain ⟨v,_,rfl⟩ := mem_image.mp hyA
      congr 1
      by_cases htU : t ∈ U
      · have hu : u = ⟨t,htU⟩ := by
          by_contra hn
          exact (Finset.disjoint_left.mp (hUDisjoint u.property htU
            (fun he => hn (Subtype.ext he)))) (hChosen u).1 hxT
        have hv : v = ⟨t,htU⟩ := by
          by_contra hn
          exact (Finset.disjoint_left.mp (hUDisjoint v.property htU
            (fun he => hn (Subtype.ext he)))) (hChosen v).1 hyT
        exact hu.trans hv.symm
      · apply hInj
        exact (hChosen u).2.symm.trans ((hKeyEq u.property ht htU (hChosen u).1 hxT).trans
          ((hKeyEq v.property ht htU (hChosen v).1 hyT).symm.trans (hChosen v).2))
    have hRed : (E t ∩ (R ∪ Add)).card ≤ 2 := by
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans (by have := hRGood t ht; omega)
    constructor
    · by_cases htU : t ∈ U
      · let u : U := ⟨t,htU⟩
        exact ⟨chosen u,(hChosen u).1,mem_union_right _ (mem_image_of_mem _ (mem_univ u))⟩
      · have hMem : (E t ∩ R).Nonempty := nonempty_iff_ne_empty.mpr
          (fun h => htU (mem_filter.mpr ⟨ht,h⟩))
        obtain ⟨x,hx⟩ := hMem
        exact ⟨x,(mem_inter.mp hx).1,mem_union_left _ (mem_inter.mp hx).2⟩
    · by_contra! hn
      have he : E t ∩ (R ∪ Add) = E t := inter_eq_left.mpr hn
      rw [he,hSize t ht] at hRed
      omega
  · exact ⟨∅,by simp [not_nonempty_iff_eq_empty.mp hT]⟩


section Triangles

open SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n))

private theorem three_edge_set [DecidableRel G.Adj] {a b c : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ({a,b,c} : Finset (Fin n)).sym2 ∩ G.edgeFinset =
      ({s(a,b),s(a,c),s(b,c)} : Finset (Sym2 (Fin n))) := by
  apply Subset.antisymm
  · simp only [subset_iff,Sym2.forall,mem_inter,mk_mem_sym2_iff,mem_insert,
      mem_edgeFinset,mem_singleton,mem_edgeSet,and_imp]
    rintro d e (rfl|rfl|rfl) (rfl|rfl|rfl) h <;> simp [*] at *
  · simp [insert_subset,mem_inter,mem_edgeFinset,hab,hac,hbc]

private theorem triangle_edge_coloring [DecidableRel G.Adj]
    (hCount : ∀ x y, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2) :
    ∃ c : Fin n → Fin n → Bool, (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
        ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b) := by
  classical
  let T := G.cliqueFinset 3
  let E (t : Finset (Fin n)) := t.sym2 ∩ G.edgeFinset
  have hSize (t : Finset (Fin n)) (ht : t ∈ T) : (E t).card = 3 := by
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    rw [show E {a,b,c} = {s(a,b),s(a,c),s(b,c)} from three_edge_set G hab hac hbc]
    refine card_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩ <;> simp [hab.ne,hac.ne,hbc.ne]
  have hDegree (e : Sym2 (Fin n)) : (T.filter fun t => e ∈ E t).card ≤ 2 := by
    rcases Sym2.mk_surjective e with ⟨⟨x,y⟩,rfl⟩
    by_cases hxy : G.Adj x y
    · let N := G.neighborFinset x ∩ G.neighborFinset y
      have hSub : (T.filter fun t => s(x,y) ∈ E t) ⊆ N.image (fun z => {x,y,z}) := by
        intro t ht
        obtain ⟨ht,hEdge⟩ := mem_filter.mp ht
        have htG := mem_cliqueFinset_iff.mp ht
        have ⟨hx,hy⟩ := mk_mem_sym2_iff.mp (mem_inter.mp hEdge).1
        have hsmall : ({x,y} : Finset (Fin n)).card < t.card := by
          rw [htG.card_eq,card_pair hxy.ne]
          decide
        obtain ⟨z,hz,hzp⟩ := exists_mem_notMem_of_card_lt_card hsmall
        have hzx : z ≠ x := fun h => hzp (by simp [h])
        have hzy : z ≠ y := fun h => hzp (by simp [h])
        have hSet : ({x,y,z} : Finset (Fin n)) = t := by
          apply eq_of_subset_of_card_le (by simp [insert_subset,hx,hy,hz])
          rw [htG.card_eq,card_insert_of_notMem (by simp [hxy.ne,hzx.symm]),card_pair hzy.symm]
        exact mem_image.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr
          (htG.isClique hx hz hzx.symm),(G.mem_neighborFinset y z).mpr
          (htG.isClique hy hz hzy.symm)⟩,hSet⟩
      exact ((card_le_card hSub).trans card_image_le).trans (hCount x y hxy)
    · have he : s(x,y) ∉ G.edgeFinset := by simpa using hxy
      have hNone : (T.filter fun t => s(x,y) ∈ E t) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact he (mem_inter.mp (mem_filter.mp ht).2).2
      change (T.filter fun t => s(x,y) ∈ E t).card ≤ 2
      rw [hNone,card_empty]
      norm_num
  obtain ⟨R,hR⟩ := red_blue T E hSize hDegree
  let c (x y : Fin n) : Bool := decide (s(x,y) ∈ R)
  refine ⟨c,?_ ,?_⟩
  · intro x y
    unfold c
    rw [Sym2.eq_swap]
  · intro x y z hxy hxz hyz b hMono
    let t : Finset (Fin n) := {x,y,z}
    have ht : t ∈ T := mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)
    have hE : E t = {s(x,y),s(x,z),s(y,z)} := three_edge_set G hxy hxz hyz
    obtain ⟨⟨r,hr,hrR⟩,⟨q,hq,hqR⟩⟩ := hR t ht
    cases b with
    | false =>
      have hnot (u v : Fin n) (hb : c u v = false) : s(u,v) ∉ R := by
        simpa [c] using hb
      simp only [hE,mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl
      · exact (hnot x y hMono.1) hrR
      · exact (hnot x z hMono.2.1) hrR
      · exact (hnot y z hMono.2.2) hrR
    | true =>
      have hmem (u v : Fin n) (hb : c u v = true) : s(u,v) ∈ R := by
        simpa [c] using hb
      simp only [hE,mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl
      · exact hqR (hmem x y hMono.1)
      · exact hqR (hmem x z hMono.2.1)
      · exact hqR (hmem y z hMono.2.2)

end Triangles

open SimpleGraph

private theorem H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅,by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s,hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : Erdos151.H n ∈ sizes := hnonempty.csSup_mem hfinite
  exact hmem F hF

private theorem transversal_of_edge_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c x y = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun h => Or.inl ((hs _ _).trans h))
      (fun h => Or.inr (fun ⟨w,hw,hw'⟩ => h ⟨w,hw',hw⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t h
    obtain ⟨x,y,z,hxy,hxz,hyz,-⟩ := is3Clique_iff.mp h
    exact hc x y z hxy.1 hxz.1 hyz.1 true
      ⟨hxy.2.resolve_right (fun h => h ⟨z,hxz.1,hyz.1⟩),
        hxz.2.resolve_right (fun h => h ⟨y,hxy.1,hyz.1.symm⟩),
        hyz.2.resolve_right (fun h => h ⟨x,hxy.1.symm,hxz.1.symm⟩)⟩
  obtain ⟨I,hI⟩ := H_attained F hF
  have hhit : G.IsCliqueTransversal Iᶜ := by
    intro t ht
    by_contra! h
    have hIn {x : Fin n} (hx : x ∈ t) : x ∈ I := by simpa using h x hx
    have hNo {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hxy : G.Adj x y) :
        c x y = false := by
      cases hb : c x y
      · rfl
      · exact (hI.isIndepSet (hIn hx) (hIn hy) hxy.ne ⟨hxy,Or.inl hb⟩).elim
    have hNotThree : t.card < 3 := by
      by_contra! hLarge
      obtain ⟨u,hu,huC⟩ := exists_subset_card_eq hLarge
      have hClique : G.IsNClique 3 u :=
        ⟨fun _ hx _ hy hxy => ht.1.1 (hu hx) (hu hy) hxy,huC⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp hClique
      have hx : x ∈ t := hu (by simp)
      have hy : y ∈ t := hu (by simp)
      have hz : z ∈ t := hu (by simp)
      exact hc x y z hxy hxz hyz false ⟨hNo hx hy hxy,hNo hx hz hxz,hNo hy hz hyz⟩
    have hTwo : t.card = 2 := by have := ht.2; omega
    obtain ⟨x,y,hxy,htxy⟩ := card_eq_two.mp hTwo
    have hx : x ∈ t := by simp [htxy]
    have hy : y ∈ t := by simp [htxy]
    have hAdj := ht.1.1 hx hy hxy
    have hN : ¬ ∃ w, G.Adj x w ∧ G.Adj y w := by
      rintro ⟨w,hwx,hwy⟩
      have hSub : G.IsClique (↑(insert w t) : Set (Fin n)) := by
        rw [coe_insert]
        apply ht.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [htxy] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwMem : w ∈ t := ht.1.2 hSub (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [htxy] using hwMem
      exact this.elim hwx.ne.symm hwy.ne.symm
    exact hI.isIndepSet (hIn hx) (hIn hy) hxy ⟨hAdj,Or.inr hN⟩
  apply csInf_le'
  exact ⟨Iᶜ,hhit,by rw [card_compl,Fintype.card_fin,hI.card_eq]⟩


theorem transversal_of_two_triangles {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hCount : ∀ x y, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  obtain ⟨c,hs,hc⟩ := triangle_edge_coloring G hCount
  exact transversal_of_edge_coloring G c hs hc

private theorem neighborhood_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (hv : Erdos151.H n ≤ G.degree v) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let N := G.neighborFinset v
  have hhit : G.IsCliqueTransversal Nᶜ := by
    intro t ht
    by_contra! h
    have hAdj (w : Fin n) (hw : w ∈ t) : G.Adj v w :=
      (G.mem_neighborFinset v w).mp (not_not.mp (by simpa only [mem_compl] using h w hw))
    have hc : G.IsClique (↑(insert v t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun w hw _ => hAdj w hw)
    have hv' : v ∈ t := ht.1.2 hc (subset_insert _ _) (mem_insert_self _ _)
    exact G.irrefl (hAdj v hv')
  refine (csInf_le' (show Nᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card=k}
    from ⟨Nᶜ,hhit,rfl⟩)).trans ?_
  rw [card_compl,Fintype.card_fin]
  exact Nat.sub_le_sub_left hv n
end Proof
end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2
end

-- BEGIN Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2
section

/-! Split the residual clique-transversal problem after threshold eleven. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2

/-- The first two thresholds of the residual problem. -/
def H1 : Prop :=
  ∀ n, (10 ≤ Erdos151.H n ∧ Erdos151.H n ≤ 11) →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- The same graph case at thresholds at least twelve. -/
def H2 : Prop :=
  ∀ n, 12 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n
end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2
end
-- STEP Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H1
example : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H1
-- END Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2

-- ANC R Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1
section

/-! Split the residual clique-transversal problem at threshold twelve. -/

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2
-- Credit: @mythintios

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1

/-- The residual clique-transversal bound at threshold twelve. -/
def H1 : Prop :=
  ∀ n, Erdos151.H n = 12 → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- The same graph case at thresholds at least thirteen. -/
def H2 : Prop :=
  ∀ n, 13 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n
end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1
end

-- BEGIN Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1
section

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2
-- Credit: @wispiANt

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1

/-- Count lone edges incident to an independent set when every free set has size at most D.
The excess sum counts repeated lone neighbors beyond the second incidence. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    ∀ D : ℕ, n ≤ cliqueTransversalNumber G + D →
    let lone := fun (x y : Fin n) => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z
    ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
      2 * n + (D + 1) * I.card + (D - G.indepNum) +
          (∑ x : Fin n, ((I.filter (lone x)).card - 2)) ≤
        (D + 4) * D + ∑ x ∈ I, (univ.filter (lone x)).card

/-- The remaining threshold problem for graphs satisfying the independent-set count. -/
def H2 : Prop :=
  ∀ (n : ℕ), 13 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    let D := Erdos151.H n - 1
    (let lone := fun (x y : Fin n) => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z
      ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
        2 * n + (D + 1) * I.card + (D - G.indepNum) +
            (∑ x : Fin n, ((I.filter (lone x)).card - 2)) ≤
          (D + 4) * D + ∑ x ∈ I, (univ.filter (lone x)).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n
end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1
end
-- STEP Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1
example : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1
-- END Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1

-- BEGIN Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3
section

/-!
A reduction of the four-clique-free case using pairs of color classes.

An edge is bare if it belongs to no triangle. In the union of two independent
color classes, deleting one endpoint per bare edge leaves a set containing no
entire nontrivial maximal clique. Summing this bound over all color pairs
gives the independent counting problem H2. For eight colors, H1 and H2 force
at least 28 bare edges in any counterexample in the range of the parent step.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3

/-- The numerical Ramsey bound follows from finite triangle-free witnesses
for orders 40 to 71 and a 32-vertex block of independence number at most 8. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ Erdos151.H n → 4 * Erdos151.H n ≤ n

/-- Sum the free-set bound over pairs of classes in a proper coloring.
The use of an ordered orientation counts each bare edge exactly once. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let b := (univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬ ∃ z, G.Adj e.1 z ∧ G.Adj e.2 z)).card
    ∀ q : ℕ, 2 ≤ q → G.Colorable q →
      (q - 1) * n ≤ q.choose 2 * (n - G.cliqueTransversalNumber) + b

/-- The remaining graphs satisfy the necessary density inequalities for every
proper coloring. In particular, an eight-colorable candidate has at least
28 bare edges. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    let b := (univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬ ∃ z, G.Adj e.1 z ∧ G.Adj e.2 z)).card
    (∀ q : ℕ, 2 ≤ q → G.Colorable q →
      (q - 1) * n ≤ q.choose 2 * (Erdos151.H n - 1) + b) →
    (G.Colorable 8 → 28 ≤ b) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n
end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3
end
-- STEP Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1
example : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1
-- STEP Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H2
example : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H2 := by
  unfold OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H2
-- END Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3

-- BEGIN Erdos155.erdos_155.R1
section

/-!
# Erdős Problem 155: split off the shift k = 1

For k = 1 the inequality F(N + 1) ≤ F(N) + 1 holds for every N: deleting N + 1 from a largest
Sidon subset of {1, …, N + 1} leaves a Sidon subset of {1, …, N}. H1 records this case; H2 is
the open part, k ≥ 2.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos155_erdos_155_R1

open Filter Erdos155

/-- The inequality for the shift k = 1. -/
def H1 : Prop := ∀ k ≥ 1, k ≤ 1 → ∀ᶠ N in atTop, F (N + k) ≤ F N + 1

/-- The inequality for every shift k ≥ 2. -/
def H2 : Prop := ∀ k ≥ 2, ∀ᶠ N in atTop, F (N + k) ≤ F N + 1
end OMA.R_Erdos155_erdos_155_R1
end
-- STEP Erdos155.erdos_155.R1.H1
example : OMA.R_Erdos155_erdos_155_R1.H1 := by
  unfold OMA.R_Erdos155_erdos_155_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos155.erdos_155.R1.H1
-- END Erdos155.erdos_155.R1

-- BEGIN Erdos158.erdos_158.R1
section

-- Reduction Erdos158.erdos_158.R1 of Erdős Problem 158
-- Credit: @marcusbuffett
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 158: the Sidon case, and the open rest

The question asks whether every infinite `B₂[2]` set `A ⊆ ℕ` has
`liminf |A ∩ [0, N)| / √N = 0`. A `B₂[1]` set is a Sidon set (`Erdos158.b2_one`), and every
Sidon set is `B₂[2]`. This separates the classical Sidon case from the open part. It is a
classical result, not progress on the question itself.

* `H1` (Erdős): every infinite Sidon set `A` has `liminf |A ∩ [0, N)| / √N = 0`. Proof sketch:
  the positive differences of a Sidon set are pairwise distinct, so at most `2D` ordered pairs
  of `A` lie at distance below `D`. Cut `[0, D K^J)` into blocks of length `D`; Cauchy-Schwarz
  on the block counts over each range of blocks `[K^j, K^(j+1))` shows that if
  `|A ∩ [0, N)| ≥ c √N` from some point on, each of the `J` ranges contributes at least
  `D / K` to the sum of squared block counts, while the pair bound caps that sum by `4 D`.
* `H2`: the same for infinite `B₂[2]` sets that are not Sidon sets. This is the open part.
-/

open Filter Real

namespace OMA.R_Erdos158_erdos_158_R1

/-- Erdős: an infinite Sidon set has `liminf |A ∩ [0, N)| / √N = 0`. -/
def H1 : Prop :=
  ∀ A : Set ℕ, A.Infinite → IsSidon A →
    liminf (fun N : ℕ => (A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ)) atTop = 0

/-- The open part: infinite `B₂[2]` sets that are not Sidon sets. -/
def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A → ¬ IsSidon A →
    liminf (fun N : ℕ => (A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ)) atTop = 0
end OMA.R_Erdos158_erdos_158_R1
end
-- STEP Erdos158.erdos_158.R1.H1
example : OMA.R_Erdos158_erdos_158_R1.H1 := by
  unfold OMA.R_Erdos158_erdos_158_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos158.erdos_158.R1.H1
-- END Erdos158.erdos_158.R1

-- BEGIN Erdos161.erdos_161.parts.ii.R2
section

-- Reduction Erdos161.erdos_161.parts.ii.R2 of Erdős Problem 161 — ii
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split of the density-comparison question at the pivot density `1/4`.
Write `F_t(n, γ)` for the least `m` such that some red/blue colouring of the `t`-subsets of `Fin n`
gives every vertex set of size at least `m` a positive and at least `γ`-fraction of edges of
each colour (this is `Hypergraph.balancedColoringThreshold`, inlined below).

* `H1` (high-density regime): for `γ ∈ [1/4, 1/2)`, `F_t(·, γ) = O(F_t(·, 1/4))`.
* `H2` (low-density regime): for `γ ∈ (0, 1/4]`, `F_t(·, 1/4) = O(F_t(·, γ))`.

The remaining comparisons follow from monotonicity of `F_t(n, γ)` in `γ`, which is proved here.
-/

namespace OMA.R_Erdos161_erdos_161_parts_ii_R2

open Filter Asymptotics

private lemma threshold_feasible (n t : ℕ) (α : ℝ) :
    ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n),
      Hypergraph.balancedColoringThreshold n t α ≤ X.card →
      ∀ b : Bool, 0 < ((X.powersetCard t).filter (fun e ↦ c e = b)).card ∧
        α * (X.card.choose t : ℝ) ≤ ((X.powersetCard t).filter (fun e ↦ c e = b)).card := by
  classical
  unfold Hypergraph.balancedColoringThreshold
  have := Nat.sInf_mem (s := {m | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
    ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
    0 < count ∧ α * (X.card.choose t : ℝ) ≤ count}) ⟨n + 1, fun _ ↦ false, fun X hX ↦ by
      have hcard : X.card ≤ n := by simpa using Finset.card_le_univ X
      omega⟩
  obtain ⟨c, hc⟩ := this
  refine ⟨c, fun X hX b ↦ ?_⟩
  have h := hc X hX b
  simp only at h
  convert h using 3

private lemma threshold_mono_density (n t : ℕ) {α β : ℝ} (hαβ : α ≤ β) :
    Hypergraph.balancedColoringThreshold n t α ≤ Hypergraph.balancedColoringThreshold n t β := by
  classical
  obtain ⟨col, hcol⟩ := threshold_feasible n t β
  unfold Hypergraph.balancedColoringThreshold
  apply Nat.sInf_le
  refine ⟨col, fun X hm b ↦ ?_⟩
  obtain ⟨hpos, hβ⟩ := hcol X hm b
  simp only
  constructor
  · convert hpos using 2
  · refine (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _)).trans (le_of_eq_of_le rfl ?_)
    convert hβ using 3

private lemma bigO_of_le (t : ℕ) {α β : ℝ} (hαβ : α ≤ β) :
    (fun n ↦ (Hypergraph.balancedColoringThreshold n t α : ℝ)) =O[atTop]
      (fun n ↦ (Hypergraph.balancedColoringThreshold n t β : ℝ)) := by
  apply IsBigO.of_bound 1
  filter_upwards with n
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] using
    (show (Hypergraph.balancedColoringThreshold n t α : ℝ) ≤
      Hypergraph.balancedColoringThreshold n t β by exact_mod_cast threshold_mono_density n t hαβ)

open scoped Classical in
/-- High-density regime: densities in `[1/4, 1/2)` are no harder than density `1/4`. -/
def H1 : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ γ : ℝ, 1 / 4 ≤ γ → γ < 1 / 2 →
    (fun n : ℕ ↦ ((sInf {m : ℕ | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
        ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
        0 < count ∧ γ * (X.card.choose t : ℝ) ≤ count} : ℕ) : ℝ)) =O[atTop]
    (fun n : ℕ ↦ ((sInf {m : ℕ | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
        ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
        0 < count ∧ (1 / 4 : ℝ) * (X.card.choose t : ℝ) ≤ count} : ℕ) : ℝ))

open scoped Classical in
/-- Low-density regime: density `1/4` is no harder than any density in `(0, 1/4]`. -/
def H2 : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
    (fun n : ℕ ↦ ((sInf {m : ℕ | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
        ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
        0 < count ∧ (1 / 4 : ℝ) * (X.card.choose t : ℝ) ≤ count} : ℕ) : ℝ)) =O[atTop]
    (fun n : ℕ ↦ ((sInf {m : ℕ | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
        ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
        0 < count ∧ γ * (X.card.choose t : ℝ) ≤ count} : ℕ) : ℝ))
end OMA.R_Erdos161_erdos_161_parts_ii_R2
end
-- STEP Erdos161.erdos_161.parts.ii.R2.H1
example : OMA.R_Erdos161_erdos_161_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos161_erdos_161_parts_ii_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos161.erdos_161.parts.ii.R2.H1
-- STEP Erdos161.erdos_161.parts.ii.R2.H2
example : OMA.R_Erdos161_erdos_161_parts_ii_R2.H2 := by
  unfold OMA.R_Erdos161_erdos_161_parts_ii_R2.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos161.erdos_161.parts.ii.R2.H2
-- END Erdos161.erdos_161.parts.ii.R2

-- BEGIN Erdos162.erdos_162.R1
section

-- Reduction Erdos162.erdos_162.R1 of Erdős Problem 162
-- Credit: @sntntHb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch. Fix 0 ≤ α < 1/2. The problem asks for a constant c with F(n, α) ~ c * log n. We
-- separate the order of magnitude from the existence of the constant:
-- * H1 (known): the probabilistic lower bound F(n, α) > c₁(α) log n with c₁(α) > 0. It is the
--   lower half of `Erdos162.erdos_162.variants.bounds`, already formalized in this repository.
-- * H2 (open): the ratio F(n, α) / log n converges to some real limit L(α).
-- Then L ≥ c₁ > 0 by H1, and F / (L * log n) = (F / log n) / L → 1, so F ~ L * log n.

namespace OMA.R_Erdos162_erdos_162_R1

open Filter Asymptotics Topology

def H1 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * Real.log n ≤ (Erdos162.F n α : ℝ)

def H2 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 → ∃ L : ℝ,
    Tendsto (fun n : ℕ => (Erdos162.F n α : ℝ) / Real.log n) atTop (𝓝 L)

lemma log_pos_eventually : ∀ᶠ n : ℕ in atTop, 0 < Real.log n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact Real.log_pos hn'
end OMA.R_Erdos162_erdos_162_R1
end
-- STEP Erdos162.erdos_162.R1.H1
example : OMA.R_Erdos162_erdos_162_R1.H1 := by
  unfold OMA.R_Erdos162_erdos_162_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos162.erdos_162.R1.H1
-- END Erdos162.erdos_162.R1

-- BEGIN Erdos165.erdos_165.variants.conjecture.R1
section

-- Credit: @skytracker404

open Filter SimpleGraph
open scoped Asymptotics Topology

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R1

/-- The lower bound of Hefty, Horn, King and Pfender, arXiv:2510.19718. -/
def H1 : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (1 - δ) * ((k : ℝ) ^ 2 / (2 * Real.log k)) ≤ (classicalRamsey 3 k : ℝ)

/-- Shearer's bound handles graphs of average degree at most `k / 2`. -/
def H2 : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (1 + δ) * ((k : ℝ) ^ 2 / (2 * Real.log k)) < n →
      G.CliqueFree 3 → 4 * G.edgeSet.ncard ≤ n * k → ¬G.IndepSetFree k

/-- The open case concerns maximal triangle-free graphs with maximum degree below `k`
and average degree above `k / 2` in every induced subgraph whose order exceeds the lower
threshold with slack `δ / 2`. -/
def H3 : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (1 + δ) * ((k : ℝ) ^ 2 / (2 * Real.log k)) < n →
      Maximal (fun H : SimpleGraph (Fin n) ↦ H.CliqueFree 3) G →
      (∀ v, (G.neighborSet v).ncard < k) →
      (∀ (m : ℕ) (e : Fin m ↪ Fin n),
        (1 + δ / 2) * ((k : ℝ) ^ 2 / (2 * Real.log k)) < m →
        m * k < 4 * (G.comap e).edgeSet.ncard) →
      ¬G.IndepSetFree k

lemma degree_lt_of_indepSetFree {n k : ℕ} {G : SimpleGraph (Fin n)}
    (htriangle : G.CliqueFree 3) (hindep : G.IndepSetFree k) (v : Fin n) :
    (G.neighborSet v).ncard < k := by
  classical
  by_contra! hdegree
  rw [← G.coe_neighborFinset v, Set.ncard_coe_finset] at hdegree
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hdegree
  apply hindep s
  refine ⟨Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree htriangle v), hcard⟩
  intro w hw
  rw [← G.coe_neighborFinset v]
  exact hs hw

lemma eventually_ramsey_property (hsparse : H2) (hdense : H3) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      (1 + δ) * ((k : ℝ) ^ 2 / (2 * Real.log k)) < n →
      (∀ G : SimpleGraph (Fin n),
        (completeGraph (Fin 3)).IsContained G ∨ (completeGraph (Fin k)).IsContained Gᶜ) := by
  classical
  have hhalf : 0 < δ / 2 := by positivity
  filter_upwards [hsparse (δ / 2) hhalf, hdense δ hδ] with k hs hd
  intro n hn G
  by_cases htriangle : G.CliqueFree 3
  · right
    apply (not_cliqueFree_iff_top_isContained k).mp
    rw [cliqueFree_compl]
    intro hindep
    obtain ⟨H, hGH, hmax⟩ := Finite.exists_le_maximal
      (p := fun H : SimpleGraph (Fin n) ↦ H.CliqueFree 3) htriangle
    have hcompl : Hᶜ.CliqueFree k := (G.cliqueFree_compl.mpr hindep).anti (compl_le_compl hGH)
    have hHindep := H.cliqueFree_compl.mp hcompl
    apply hd n H hn hmax (degree_lt_of_indepSetFree hmax.prop hHindep) _ hHindep
    intro m e hm
    by_contra! hedge
    have hsub := SimpleGraph.Embedding.comap e H
    have hsubtriangle : (H.comap e).CliqueFree 3 := hmax.prop.comap hsub.isContained
    have hsubcompl : (H.comap e)ᶜ.CliqueFree k :=
      hcompl.comap (SimpleGraph.Embedding.complEquiv hsub).isContained
    exact hs m (H.comap e) hm hsubtriangle hedge ((H.comap e).cliqueFree_compl.mp hsubcompl)
  · exact Or.inl ((not_cliqueFree_iff_top_isContained 3).mp htriangle)
end OMA.R_Erdos165_erdos_165_variants_conjecture_R1
end
-- STEP Erdos165.erdos_165.variants.conjecture.R1.H1
example : OMA.R_Erdos165_erdos_165_variants_conjecture_R1.H1 := by
  unfold OMA.R_Erdos165_erdos_165_variants_conjecture_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos165.erdos_165.variants.conjecture.R1.H1
-- STEP Erdos165.erdos_165.variants.conjecture.R1.H2
example : OMA.R_Erdos165_erdos_165_variants_conjecture_R1.H2 := by
  unfold OMA.R_Erdos165_erdos_165_variants_conjecture_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos165.erdos_165.variants.conjecture.R1.H2
-- END Erdos165.erdos_165.variants.conjecture.R1

-- BEGIN Erdos165.erdos_165.variants.conjecture.R2
section

/-! The upper-bound step is restricted to graphs of minimal edge set at extremal order. -/

-- Reduction Erdos165.erdos_165.variants.conjecture.R2 of Erdős Problem 165 — conjecture
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R2

open Filter SimpleGraph

/-- The lower estimate of Hefty, Horn, King and Pfender. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (1 - ε) * ((k : ℝ) ^ 2 / (2 * Real.log k)) ≤ (classicalRamsey 3 k : ℝ)

/-- It suffices to bound the order of edge-minimal graphs avoiding an independent
k-set in which each independent set has a disjoint independent (k-1)-set. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
      Minimal (fun H : SimpleGraph (Fin n) ↦ H.IndepSetFree k) G →
      (∀ S : Finset (Fin n), G.IsIndepSet S →
        ∃ T : Finset (Fin n), Disjoint S T ∧ G.IsNIndepSet (k - 1) T) →
      (n : ℝ) + 1 ≤ (1 + ε) * ((k : ℝ) ^ 2 / (2 * Real.log k))

/-- Maximal order forces independent sets to have disjoint maximum witnesses. -/
lemma avoid_at_extremal_order {n k : ℕ} (hr : classicalRamsey 3 k = n + 1)
    {G : SimpleGraph (Fin n)} (hg : G.CliqueFree 3) (hi : G.IndepSetFree k)
    (S : Finset (Fin n)) (hs : G.IsIndepSet S) :
    ∃ T : Finset (Fin n), Disjoint S T ∧ G.IsNIndepSet (k - 1) T := by
  classical
  let A := {m : ℕ | ∀ C : SimpleGraph (Fin m),
    (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ}
  have hr' : sInf A = n + 1 := hr
  have hA : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hr'
    simp at hr'
  have hmem : n + 1 ∈ A := hr' ▸ Nat.sInf_mem hA
  let F : SimpleGraph (Option (Fin n)) := {
    Adj
      | none, none => False
      | some x, none | none, some x => x ∈ S
      | some x, some y => G.Adj x y
    symm := by
      constructor
      rintro (_ | x) (_ | y) h <;> first | exact h | exact G.adj_symm h
    loopless := by
      constructor
      rintro (_ | x)
      · exact id
      · exact G.loopless.irrefl x }
  let e := SimpleGraph.Embedding.comap (finSuccEquiv n).toEmbedding F
  have hor := hmem (F.comap (finSuccEquiv n))
  have hfree : F.CliqueFree 3 := by
    intro U hU
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hU
    cases a <;> cases b <;> cases c <;> simp only [F] at hab hac hbc
    all_goals first
      | contradiction
      | exact hs hab hac hbc.ne hbc
      | exact hs hab hbc hac.ne hac
      | exact hs hac hbc hab.ne hab
      | exact hg _ (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  obtain ⟨U, hU⟩ : ∃ U, F.IsNIndepSet k U := by
    have hn : ¬ F.IndepSetFree k := by
      intro hf
      rcases hor with ht | ha
      · exact ((not_cliqueFree_iff_top_isContained 3).mpr (ht.trans e.isContained)) hfree
      · exact ((not_cliqueFree_iff_top_isContained k).mpr
          (ha.trans (SimpleGraph.Embedding.complEquiv e).isContained)) (F.cliqueFree_compl.mpr hf)
    simpa only [IndepSetFree, not_forall, not_not] using hn
  have hold : G.IsIndepSet U.eraseNone := by
    intro a ha b hb hab
    exact hU.isIndepSet (Finset.mem_eraseNone.mp ha) (Finset.mem_eraseNone.mp hb)
      (fun h => hab (Option.some.inj h))
  have hnew : none ∈ U := by
    by_contra h
    exact hi U.eraseNone ⟨hold, (Finset.card_eraseNone_of_not_mem h).trans hU.card_eq⟩
  refine ⟨U.eraseNone, Finset.disjoint_left.mpr ?_, hold, ?_⟩
  · intro x hx hxU
    exact hU.isIndepSet hnew (Finset.mem_eraseNone.mp hxU) (by simp) hx
  · rw [Finset.card_eraseNone_of_mem hnew, hU.card_eq]

lemma extremal_witness {n k : ℕ} (hr : classicalRamsey 3 k = n + 1) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      Minimal (fun H : SimpleGraph (Fin n) ↦ H.IndepSetFree k) G ∧
      ∀ S : Finset (Fin n), G.IsIndepSet S →
        ∃ T : Finset (Fin n), Disjoint S T ∧ G.IsNIndepSet (k - 1) T := by
  classical
  have hlt : n < classicalRamsey 3 k := by omega
  unfold classicalRamsey graphRamsey at hlt
  have h := Nat.notMem_of_lt_sInf hlt
  simp only [Set.mem_ofPred_eq, not_forall, not_or] at h
  obtain ⟨C, hc, hi⟩ := h
  have hc' : C.CliqueFree 3 := by
    by_contra hn
    exact hc ((not_cliqueFree_iff_top_isContained 3).mp hn)
  have hi' : C.IndepSetFree k := by
    apply C.cliqueFree_compl.mp
    by_contra hn
    exact hi ((not_cliqueFree_iff_top_isContained k).mp hn)
  obtain ⟨G, hGC, hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun H : SimpleGraph (Fin n) ↦ H.IndepSetFree k) C hi'
  have hg := hc'.anti hGC
  exact ⟨G, hg, hm, avoid_at_extremal_order hr hg hm.prop⟩
end OMA.R_Erdos165_erdos_165_variants_conjecture_R2
end
-- STEP Erdos165.erdos_165.variants.conjecture.R2.H1
example : OMA.R_Erdos165_erdos_165_variants_conjecture_R2.H1 := by
  unfold OMA.R_Erdos165_erdos_165_variants_conjecture_R2.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos165.erdos_165.variants.conjecture.R2.H1
-- END Erdos165.erdos_165.variants.conjecture.R2

-- BEGIN Erdos17.erdos_17.variants.upper_BES.R1
section

/-! The Blomer, Elsholtz and Schlage-Puchta bound for cluster primes from Elsholtz's stronger
one. Elsholtz, On cluster primes, Acta Arith. 109 (2003), bounds the number of cluster primes
up to x by x exp (-c (log log x)^2) for every c < 1/8; this is the catalogue's
Erdos17.erdos_17.variants.upper_Elsholtz. For every A the function x exp (-c (log log x)^2)
is O(x / (log x)^A), because (log x)^A = exp (A log log x) and c y^2 ≥ A y once y ≥ A / c.
That comparison is a statement about real functions only. -/

namespace OMA.R_Erdos17_erdos_17_variants_upper_BES_R1
open Filter Asymptotics

/-- Elsholtz's bound for the number of cluster primes. -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ c ∈ Set.Ioo (0 : ℝ) (1 / 8),
  IsBigOWith C atTop (fun x : ℕ ↦ (Erdos17.clusterPrimeCount x : ℝ))
    (fun x : ℕ ↦ (x : ℝ) * Real.exp (-c * (Real.log (Real.log x)) ^ 2))

/-- x exp (-c (log log x)^2) is O(x / (log x)^A) for all positive A and c. -/
def H2 : Prop := ∀ A : ℝ, 0 < A → ∀ c : ℝ, 0 < c →
  (fun x : ℕ ↦ (x : ℝ) * Real.exp (-c * (Real.log (Real.log x)) ^ 2)) =O[atTop]
    (fun x : ℕ ↦ (x : ℝ) / (Real.log x) ^ A)
end OMA.R_Erdos17_erdos_17_variants_upper_BES_R1
end
-- STEP Erdos17.erdos_17.variants.upper_BES.R1.H1
example : OMA.R_Erdos17_erdos_17_variants_upper_BES_R1.H1 := by
  unfold OMA.R_Erdos17_erdos_17_variants_upper_BES_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos17.erdos_17.variants.upper_BES.R1.H1
-- STEP Erdos17.erdos_17.variants.upper_BES.R1.H2
example : OMA.R_Erdos17_erdos_17_variants_upper_BES_R1.H2 := by
  unfold OMA.R_Erdos17_erdos_17_variants_upper_BES_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos17.erdos_17.variants.upper_BES.R1.H2
-- END Erdos17.erdos_17.variants.upper_BES.R1

-- BEGIN Erdos170.erdos170.existing_bounds.R1
section

-- Reduction Erdos170.erdos170.existing_bounds.R1 of Erdos Problem 170 (existing bounds)
-- Credit: @green-notes
-- Splits the three classical theorems in Erdos170.erdos170.existing_bounds:
--   H1: Erdos-Gal (1948) existence of the limit of F(N) / sqrt(N).
--   H2: Leech (1956) trigonometric lower bound on (F(N) / sqrt(N))^2.
--   H3: Wichmann (1963) constructive ruler upper bound on F(N) / sqrt(N).

/-!
# Reduction of Erdős Problem 170 (existing bounds)
Splits the existence of the limit (Erdős-Gál 1948), Leech's trigonometric lower bound (1956),
and Wichmann's constructive upper bound (1963) into three independent subgoals.
-/

namespace OMA.R_Erdos170_erdos170_existing_bounds_R1

-- Existence of the limit lim_{N -> infty} F(N) / sqrt(N) (Erdos-Gal 1948).
def H1 : Prop :=
  ∃ x : ℝ, Filter.Tendsto (fun N : ℕ => (Erdos170.F N : ℝ) / √(N : ℝ)) Filter.atTop (nhds x)

-- Leech (1956) lower bound: for every theta != 0 and eps > 0, eventually
-- (F(N) / sqrt(N))^2 >= 2 * (1 - sin(theta) / theta) - eps.
def H2 : Prop :=
  ∀ θ : ℝ, θ ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in Filter.atTop,
      2 * (1 - Real.sin θ / θ) - ε ≤ ((Erdos170.F N : ℝ) / √(N : ℝ)) ^ 2

-- Wichmann (1963) upper bound: for every eps > 0, eventually
-- F(N) / sqrt(N) <= sqrt(3) + eps.
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in Filter.atTop,
      (Erdos170.F N : ℝ) / √(N : ℝ) ≤ Erdos170.upper_bound + ε
end OMA.R_Erdos170_erdos170_existing_bounds_R1
end
-- STEP Erdos170.erdos170.existing_bounds.R1.H1
example : OMA.R_Erdos170_erdos170_existing_bounds_R1.H1 := by
  unfold OMA.R_Erdos170_erdos170_existing_bounds_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos170.erdos170.existing_bounds.R1.H1
-- STEP Erdos170.erdos170.existing_bounds.R1.H2
example : OMA.R_Erdos170_erdos170_existing_bounds_R1.H2 := by
  unfold OMA.R_Erdos170_erdos170_existing_bounds_R1.H2
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos170.erdos170.existing_bounds.R1.H2
-- STEP Erdos170.erdos170.existing_bounds.R1.H3
example : OMA.R_Erdos170_erdos170_existing_bounds_R1.H3 := by
  unfold OMA.R_Erdos170_erdos170_existing_bounds_R1.H3
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos170.erdos170.existing_bounds.R1.H3
-- END Erdos170.erdos170.existing_bounds.R1

-- BEGIN Erdos173.erdos_173.R1
section

/-!
The proof of Erdős 173 transported to the Euclidean plane separates the finite
configuration that rules out a side length from the theorem that a two-colouring
can rule out at most one equilateral side length. See the proof of Erdős Problem
173 at https://github.com/plasma-ai/erdos-173, especially FinalAssembly.lean.
-/

namespace OMA.R_Erdos173_erdos_173_R1

open Affine
open scoped Congruent EuclideanGeometry

/-- A missing triangle forces each of its side lengths to be missing for equilateral triangles. -/
def H1 : Prop :=
  ∀ (c : EuclideanSpace ℝ (Fin 2) → Fin 2)
    (T : Triangle ℝ (EuclideanSpace ℝ (Fin 2))), ¬ Erdos173.HasMonochromaticCopy c T →
    ∀ i j, i ≠ j → ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 2),
    (∀ a b, a ≠ b → dist (v a) (v b) = dist (T.points i) (T.points j)) →
    ¬ ∃ k, ∀ a, c (v a) = k

/-- A two-colouring can avoid equilateral triangles at only one positive side length. -/
def H2 : Prop :=
  ∀ (c : EuclideanSpace ℝ (Fin 2) → Fin 2) (s t : ℝ), 0 < s → 0 < t →
    (∀ v : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀ a b, a ≠ b → dist (v a) (v b) = s) →
      ¬ ∃ k, ∀ a, c (v a) = k) →
    (∀ v : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀ a b, a ≠ b → dist (v a) (v b) = t) →
      ¬ ∃ k, ∀ a, c (v a) = k) →
    s = t
end OMA.R_Erdos173_erdos_173_R1
end
-- STEP Erdos173.erdos_173.R1.H1
example : OMA.R_Erdos173_erdos_173_R1.H1 := by
  unfold OMA.R_Erdos173_erdos_173_R1.H1
  (first
    | decide
    | (intros; rfl)
    | (intros; omega)
    | (intros; simp_all)
    | (intros; norm_num [*] at *)
    | (intros; positivity)
    | aesop)
-- ENDSTEP Erdos173.erdos_173.R1.H1
-- END Erdos173.erdos_173.R1
