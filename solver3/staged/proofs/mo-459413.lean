import OMAStatements.S_mo_459413
import Mathlib

namespace OMA.S_mo_459413.Proof
open OMA.S_mo_459413
universe u

theorem exists_max {V : Type u} (G : SimpleGraph V) (t : Set V) (ht : G.IsClique t) :
    ∃ m, t ⊆ m ∧ Maximal G.IsClique m := by
  refine zorn_subset_nonempty {s | G.IsClique s} ?_ t ht
  intro c hc hchain _
  refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
  intro a ha b hb hab
  obtain ⟨s1, hs1, ha1⟩ := ha
  obtain ⟨s2, hs2, hb2⟩ := hb
  rcases hchain.total hs1 hs2 with h | h
  · exact hc hs2 (h ha1) hb2 hab
  · exact hc hs1 ha1 (h hb2) hab

theorem indep_eq {V : Type u} (G : SimpleGraph V) :
    (Gᶜ.IsIndepSet : Set V → Prop) = G.IsClique :=
  funext fun _ => propext (SimpleGraph.isIndepSet_compl G)

theorem partA1 {V : Type u} (G : SimpleGraph V) : UniformMaximalCliques G ↔ WellCovered Gᶜ := by
  unfold UniformMaximalCliques WellCovered
  rw [indep_eq]
  constructor
  · intro h s hs t ht
    obtain ⟨m, htm, hm⟩ := exists_max G t ht
    calc Cardinal.mk t ≤ Cardinal.mk m := Cardinal.mk_le_mk_of_subset htm
      _ = Cardinal.mk s := h m s hm hs
  · intro h s t hs ht
    exact le_antisymm (h t ht s hs.prop) (h s hs t ht.prop)

theorem tri {V : Type u} {G : SimpleGraph V} (hG : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  exact hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

theorem pair_clique {V : Type u} {G : SimpleGraph V} {v w : V} (hvw : G.Adj v w) :
    G.IsClique {v, w} := by
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact hvw
  · exact hvw.symm
  · exact absurd rfl hab

theorem edge_max {V : Type u} {G : SimpleGraph V} (hG : G.CliqueFree 3) {v w : V}
    (hvw : G.Adj v w) : Maximal G.IsClique {v, w} := by
  refine ⟨pair_clique hvw, ?_⟩
  intro t ht hsub x hx
  by_contra hxn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxn
  have hv : v ∈ t := hsub (by simp)
  have hw : w ∈ t := hsub (by simp)
  exact tri hG hvw (ht hv hx (Ne.symm hxn.1)) (ht hw hx (Ne.symm hxn.2))

theorem iso_max {V : Type u} {G : SimpleGraph V} {x : V} (hx : G.IsIsolated x) :
    Maximal G.IsClique {x} := by
  refine ⟨Set.pairwise_singleton _ _, ?_⟩
  intro t ht hsub y hy
  by_contra hne
  exact hx y (ht (hsub rfl) hy (fun h => hne h.symm))

theorem card_pair {V : Type u} {v w : V} (h : v ≠ w) : Cardinal.mk ({v, w} : Set V) = 2 := by
  rw [Cardinal.mk_insert (by simpa using h), Cardinal.mk_singleton]
  norm_num

theorem nonempty_of_max {V : Type u} {G : SimpleGraph V} {s : Set V} (hs : Maximal G.IsClique s)
    (x : V) : s.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have := hs.2 (Set.pairwise_singleton x _) (by rw [hne]; exact Set.empty_subset _)
  rw [hne] at this
  exact this rfl

theorem bot_card {V : Type u} {s : Set V} (hs : Maximal (⊥ : SimpleGraph V).IsClique s) (x : V) :
    Cardinal.mk s = 1 := by
  obtain ⟨a, ha⟩ := nonempty_of_max hs x
  have hsub : s.Subsingleton := by
    intro b hb c hc
    by_contra hbc
    exact hs.1 hb hc hbc
  rw [hsub.eq_singleton_of_mem ha, Cardinal.mk_singleton]

theorem two_card {V : Type u} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    (hni : ∀ v : V, ¬ G.IsIsolated v) {s : Set V} (hs : Maximal G.IsClique s) (x : V) :
    Cardinal.mk s = 2 := by
  obtain ⟨v, hv⟩ := nonempty_of_max hs x
  have hv' := hni v
  unfold SimpleGraph.IsIsolated at hv'
  push Not at hv'
  obtain ⟨w, hw⟩ := hv'
  have hex : ∃ w' ∈ s, w' ≠ v := by
    by_contra hcon
    push Not at hcon
    have hsub : s ⊆ {v, w} := by
      intro y hy
      rw [hcon y hy]
      simp
    have := hs.2 (pair_clique hw) hsub
    have hws : w ∈ s := this (by simp)
    exact G.ne_of_adj hw (hcon w hws).symm
  obtain ⟨w', hw's, hne⟩ := hex
  have hadj : G.Adj v w' := hs.1 hv hw's hne.symm
  have hseq : s = {v, w'} := by
    apply Set.Subset.antisymm
    · intro y hy
      by_contra hyn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hyn
      exact tri hG hadj (hs.1 hv hy (Ne.symm hyn.1)) (hs.1 hw's hy (Ne.symm hyn.2))
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hv
      · exact hw's
  rw [hseq, card_pair hne.symm]

theorem partA2 {V : Type u} (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    UniformMaximalCliques G ↔ G = ⊥ ∨ ∀ v : V, ¬ G.IsIsolated v := by
  constructor
  · intro hU
    by_contra hcon
    push Not at hcon
    obtain ⟨hnb, x, hx⟩ := hcon
    obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.1 hnb
    have h := hU _ _ (edge_max hG hab) (iso_max hx)
    rw [card_pair (G.ne_of_adj hab), Cardinal.mk_singleton] at h
    norm_num at h
  · intro h s t hs ht
    by_cases hV : Nonempty V
    · obtain ⟨x⟩ := hV
      rcases h with rfl | hni
      · rw [bot_card hs x, bot_card ht x]
      · rw [two_card hG hni hs x, two_card hG hni ht x]
    · rw [not_nonempty_iff] at hV
      rw [Set.eq_empty_of_isEmpty s, Set.eq_empty_of_isEmpty t]

def prism : SimpleGraph (Fin 3 × Fin 2) where
  Adj x y := (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 rfl
    · exact h2 rfl⟩

instance : DecidableRel prism.Adj := fun x y => by
  unfold prism
  infer_instance

def tr (d : Fin 3 × Fin 2) : prism ≃g prism where
  toEquiv := Equiv.addRight d
  map_rel_iff' := by
    intro a b
    simp [prism]

def Tf : Finset (Fin 3 × Fin 2) := Finset.univ.filter fun x => x.2 = 0
def Ef : Finset (Fin 3 × Fin 2) := Finset.univ.filter fun x => x.1 = 0

theorem T_max : Maximal prism.IsClique (Tf : Set (Fin 3 × Fin 2)) := by
  have h1 : ∀ a b : Fin 3 × Fin 2, a ∈ Tf → b ∈ Tf → a ≠ b → prism.Adj a b := by decide
  have h2 : ∀ y : Fin 3 × Fin 2, y ∉ Tf → ∃ z, z ∈ Tf ∧ z ≠ y ∧ ¬ prism.Adj z y := by decide
  refine ⟨fun a ha b hb hab => h1 a b ha hb hab, ?_⟩
  intro t ht hsub y hy
  by_contra hyn
  obtain ⟨z, hz, hne, hnadj⟩ := h2 y hyn
  exact hnadj (ht (hsub hz) hy hne)

theorem E_max : Maximal prism.IsClique (Ef : Set (Fin 3 × Fin 2)) := by
  have h1 : ∀ a b : Fin 3 × Fin 2, a ∈ Ef → b ∈ Ef → a ≠ b → prism.Adj a b := by decide
  have h2 : ∀ y : Fin 3 × Fin 2, y ∉ Ef → ∃ z, z ∈ Ef ∧ z ≠ y ∧ ¬ prism.Adj z y := by decide
  refine ⟨fun a ha b hb hab => h1 a b ha hb hab, ?_⟩
  intro t ht hsub y hy
  by_contra hyn
  obtain ⟨z, hz, hne, hnadj⟩ := h2 y hyn
  exact hnadj (ht (hsub hz) hy hne)

theorem partB : (∀ v, Nat.card (prism.neighborSet v) = 3) ∧
    VertexTransitive prism ∧ ¬ UniformMaximalCliques prism := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [Nat.card_eq_fintype_card]
    revert v
    decide
  · intro v w
    refine ⟨tr (w - v), ?_⟩
    show v + (w - v) = w
    abel
  · intro h
    have := congrArg Cardinal.toNat (h _ _ T_max E_max)
    change Nat.card (Tf : Set (Fin 3 × Fin 2)) = Nat.card (Ef : Set (Fin 3 × Fin 2)) at this
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Set.ncard_coe_finset] at this
    revert this
    decide

end OMA.S_mo_459413.Proof

open OMA.S_mo_459413 OMA.S_mo_459413.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_459413.main := by
  exact ⟨fun V G => ⟨partA1 G, partA2 G⟩, prism, partB⟩
