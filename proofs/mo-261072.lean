import OMAStatements.S_mo_261072

open OMA.S_mo_261072 SimpleGraph

namespace P261072

theorem odd_cycle {V : Type} {H : SimpleGraph V} (n : ℕ) :
    ∀ (u : V) (w : H.Walk u u), w.length = n → Odd n →
      ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧ Odd c.length := by
  classical
  refine Nat.strong_induction_on n ?_
  intro n ih u w hlen hodd
  cases w with
  | nil =>
    rw [Walk.length_nil] at hlen
    subst hlen
    exact absurd hodd (Nat.not_odd_iff_even.2 ⟨0, rfl⟩)
  | cons h p =>
    rename_i v
    rw [Walk.length_cons] at hlen
    by_cases hp : p.support.Nodup
    · have hpath : p.IsPath := (Walk.isPath_def p).2 hp
      by_cases he : s(u, v) ∈ p.edges
      · exfalso
        cases p with
        | nil => simp at he
        | cons h2 p2 =>
          rename_i z
          rw [Walk.edges_cons, List.mem_cons] at he
          rw [Walk.support_cons, List.nodup_cons] at hp
          rcases he with he | he
          · have huz : u = z := by
              rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 (H.ne_of_adj h)
              · exact h1
            cases p2 with
            | nil =>
              rw [Walk.length_cons, Walk.length_nil] at hlen
              have h2n : n = 2 := by omega
              subst h2n
              exact absurd hodd (Nat.not_odd_iff_even.2 ⟨1, rfl⟩)
            | cons h3 p3 =>
              have hn := hp.2
              rw [Walk.support_cons, List.nodup_cons] at hn
              apply hn.1
              rw [← huz]
              exact p3.end_mem_support
          · exact hp.1 (p2.snd_mem_support_of_mem_edges he)
      · refine ⟨u, Walk.cons h p, (Walk.cons_isCycle_iff p h).2 ⟨hpath, he⟩, ?_⟩
        rw [Walk.length_cons, hlen]
        exact hodd
    · obtain ⟨x, hx⟩ : ∃ x, 1 < p.support.count x := by
        by_contra hc
        apply hp
        rw [List.nodup_iff_count_le_one]
        intro a
        by_contra ha
        exact hc ⟨a, by omega⟩
      have hxs : x ∈ p.support := List.count_pos_iff.1 (by omega)
      have hsplit := p.take_spec hxs
      have hc1 := p.count_support_takeUntil_eq_one hxs
      have hcount : p.support.count x = (p.takeUntil x hxs).support.count x +
          (p.dropUntil x hxs).support.tail.count x := by
        conv_lhs => rw [← hsplit]
        rw [Walk.support_append, List.count_append]
      have hx2 : x ∈ (p.dropUntil x hxs).support.tail := List.count_pos_iff.1 (by omega)
      have hlenp : p.length = (p.takeUntil x hxs).length + (p.dropUntil x hxs).length := by
        conv_lhs => rw [← hsplit]
        rw [Walk.length_append]
      generalize p.dropUntil x hxs = q2 at hx2 hlenp
      cases q2 with
      | nil => simp at hx2
      | cons h' q3 =>
        rename_i y
        rw [Walk.support_cons, List.tail_cons] at hx2
        rw [Walk.length_cons] at hlenp
        have hlen3 : q3.length = (q3.takeUntil x hx2).length + (q3.dropUntil x hx2).length := by
          conv_lhs => rw [← q3.take_spec hx2]
          rw [Walk.length_append]
        rcases Nat.even_or_odd ((q3.takeUntil x hx2).length + 1) with hA | hA
        · have hB : Odd ((Walk.cons h ((p.takeUntil x hxs).append (q3.dropUntil x hx2))).length) := by
            rw [Walk.length_cons, Walk.length_append]
            rw [Nat.odd_iff] at hodd ⊢
            rw [Nat.even_iff] at hA
            omega
          exact ih _ (by rw [Walk.length_cons, Walk.length_append]; omega) u _ rfl hB
        · refine ih _ ?_ x (Walk.cons h' (q3.takeUntil x hx2)) rfl ?_
          · rw [Walk.length_cons]
            omega
          · rw [Walk.length_cons]
            exact hA

end P261072

theorem OMA.solution : type_of% @OMA.S_mo_261072.main := by
  intro V _ G
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, ?_⟩
    have h0 : mono G (∅ : Set V) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro e ⟨_, a, _, _, _⟩
      exact hV.elim a
    rw [h0, Set.ncard_empty]
    exact Nat.zero_le _
  · have : Nonempty (Sym2 V) := ⟨s(Classical.arbitrary V, Classical.arbitrary V)⟩
    have hne : ∀ S ∈ oddCycles G, ∃ e, e ∈ S := by
      rintro S ⟨v, p, hc, _, rfl⟩
      cases p with
      | nil => exact absurd hc Walk.not_isCycle_nil
      | cons h q => exact ⟨_, List.mem_cons_self ..⟩
    choose! f hf using hne
    have hcol : (G.deleteEdges (f '' oddCycles G)).Colorable 2 := by
      rw [two_colorable_iff_forall_loop_even]
      intro u w
      by_contra hw
      rw [Nat.not_even_iff_odd] at hw
      obtain ⟨v, c, hc, hco⟩ := P261072.odd_cycle w.length u w rfl hw
      have hS : {e | e ∈ c.edges} ∈ oddCycles G :=
        ⟨v, c.mapLe (G.deleteEdges_le _), hc.mapLe _, by rw [Walk.length_mapLe]; exact hco,
          by rw [Walk.edges_mapLe_eq_edges]⟩
      have hfS' : f {e | e ∈ c.edges} ∈ c.edges := hf _ hS
      have hin := c.edges_subset_edgeSet hfS'
      rw [SimpleGraph.edgeSet_deleteEdges] at hin
      exact hin.2 ⟨_, hS, rfl⟩
    obtain ⟨col⟩ := hcol
    refine ⟨{v | col v = 0}, ?_⟩
    have hsub : mono G {v | col v = 0} ⊆ f '' oddCycles G := by
      rintro e ⟨he, a, b, rfl, hab⟩
      by_contra heR
      have hadj : (G.deleteEdges (f '' oddCycles G)).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨(SimpleGraph.mem_edgeSet G).1 he, heR⟩
      apply col.valid hadj
      have key : ∀ x y : Fin 2, (x = 0 ↔ y = 0) → x = y := by decide
      exact key _ _ hab
    calc (mono G {v | col v = 0}).ncard ≤ (f '' oddCycles G).ncard := Set.ncard_le_ncard hsub
      _ ≤ (oddCycles G).ncard := Set.ncard_image_le
