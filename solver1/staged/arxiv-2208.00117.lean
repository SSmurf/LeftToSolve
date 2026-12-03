import OMAStatements.S_arxiv_2208_00117

namespace P220800117

open OMA.S_arxiv_2208_00117

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem indep_of_ais (k : ℕ) (S : Finset V) (hS : IsAugmentedIndepSet G k S) :
    ∃ T : Finset V, G.IsIndepSet (T : Set V) ∧ T.card = k := by
  classical
  obtain ⟨r, hcard, hE, hmatch, -⟩ := hS
  let f := Fintype.equivFin V
  let R := S.filter (fun a => ∃ b ∈ S, G.Adj a b ∧ f b < f a)
  let T := S.filter (fun a => ¬ ∃ b ∈ S, G.Adj a b ∧ f b < f a)
  refine ⟨T, ?_, ?_⟩
  · intro a ha b hb hab hadj
    have ha' := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    rcases lt_or_gt_of_ne (f.injective.ne hab) with h | h
    · exact hb'.2 ⟨a, ha'.1, hadj.symm, h⟩
    · exact ha'.2 ⟨b, hb'.1, hadj, h⟩
  · have hR : R.card = r := by
      rw [← hE, ← Set.ncard_coe_finset]
      refine Set.ncard_congr
        (fun a ha => s(a, Classical.choose (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2))
        ?_ ?_ ?_
      · intro a ha
        obtain ⟨hbS, hadj, _⟩ := Classical.choose_spec (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
        refine ⟨hadj, fun x hx => ?_⟩
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
        · exact hbS
      · intro a b ha hb hab
        obtain ⟨_, _, hfa⟩ := Classical.choose_spec (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
        obtain ⟨_, _, hfb⟩ := Classical.choose_spec (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
        rcases Sym2.eq_iff.1 hab with ⟨h, _⟩ | ⟨h1, h2⟩
        · exact h
        · exfalso
          rw [← h1] at hfb
          rw [h2] at hfa
          exact lt_asymm hfa hfb
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          obtain ⟨hadj, hxy⟩ := he
          rw [SimpleGraph.mem_edgeSet] at hadj
          have hx : x ∈ S := hxy x (Sym2.mem_mk_left x y)
          have hy : y ∈ S := hxy y (Sym2.mem_mk_right x y)
          rcases lt_or_gt_of_ne (f.injective.ne (G.ne_of_adj hadj)) with h | h
          · have hyR : y ∈ R := Finset.mem_filter.2 ⟨hy, x, hx, hadj.symm, h⟩
            refine ⟨y, Finset.mem_coe.2 hyR, ?_⟩
            obtain ⟨hcS, hcadj, _⟩ := Classical.choose_spec (Finset.mem_filter.1 hyR).2
            have := hmatch y hy _ hcS x hx hcadj hadj.symm
            rw [this, Sym2.eq_swap]
          · have hxR : x ∈ R := Finset.mem_filter.2 ⟨hx, y, hy, hadj, h⟩
            refine ⟨x, Finset.mem_coe.2 hxR, ?_⟩
            obtain ⟨hcS, hcadj, _⟩ := Classical.choose_spec (Finset.mem_filter.1 hxR).2
            have := hmatch x hx _ hcS y hy hcadj hadj
            rw [this]
    have := Finset.card_filter_add_card_filter_not
      (s := S) (fun a => ∃ b ∈ S, G.Adj a b ∧ f b < f a)
    change R.card + T.card = S.card at this
    omega

theorem exists_ais : ∃ S : Finset V, IsAugmentedIndepSet G G.indepNum S := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hIind := hI.isIndepSet
  have hIcard := hI.card_eq
  have hmaxI : ∀ v, v ∉ I → ∃ x ∈ I, G.Adj v x := by
    intro v hv
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hind : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      refine hIind.insert fun y hy _ => ⟨hcon y hy, fun h => hcon y hy h.symm⟩
    have := hind.card_le_indepNum
    rw [Finset.card_insert_of_notMem hv] at this
    omega
  let P : Finset V → Prop := fun M => Disjoint M I ∧
    ∀ a ∈ I ∪ M, ∀ b ∈ I ∪ M, ∀ c ∈ I ∪ M, G.Adj a b → G.Adj a c → b = c
  have hP0 : P ∅ := by
    refine ⟨Finset.disjoint_empty_left _, ?_⟩
    intro a ha b hb c hc hab hac
    simp only [Finset.union_empty] at ha hb hc
    exact absurd hab (hIind ha hb (G.ne_of_adj hab))
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset V)).filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  obtain ⟨hdisj, hmatch⟩ := (Finset.mem_filter.1 hMmem).2
  have hMI : ∀ u, u ∈ M → u ∉ I := fun u hu => Finset.disjoint_left.1 hdisj hu
  let p : V → V := fun v => if h : v ∉ I then Classical.choose (hmaxI v h) else v
  have hp : ∀ v, v ∉ I → p v ∈ I ∧ G.Adj v (p v) := by
    intro v hv
    simp only [p, dif_pos hv]
    exact Classical.choose_spec (hmaxI v hv)
  refine ⟨I ∪ M, M.card, ?_, ?_, hmatch, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj.symm, hIcard]
  · symm
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun u _ => s(u, p u)) ?_ ?_ ?_
    · intro u hu
      have hu' := hMI u (Finset.mem_coe.1 hu)
      obtain ⟨hpI, hadj⟩ := hp u hu'
      refine ⟨hadj, fun x hx => ?_⟩
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_coe.1 hu)
      · exact Finset.mem_union_left _ hpI
    · intro u w hu hw huw
      rcases Sym2.eq_iff.1 huw with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exfalso
        have hw' := hMI w (Finset.mem_coe.1 hw)
        have hu' : u ∈ M := Finset.mem_coe.1 hu
        rw [h] at hu'
        exact hMI _ hu' (hp w hw').1
    · intro e he
      induction e using Sym2.ind with
      | h x y =>
        obtain ⟨hadj, hxy⟩ := he
        rw [SimpleGraph.mem_edgeSet] at hadj
        have hx : x ∈ I ∪ M := hxy x (Sym2.mem_mk_left x y)
        have hy : y ∈ I ∪ M := hxy y (Sym2.mem_mk_right x y)
        by_cases hxI : x ∈ I
        · have hyI : y ∉ I := fun hyI => hIind hxI hyI (G.ne_of_adj hadj) hadj
          have hyM : y ∈ M := (Finset.mem_union.1 hy).resolve_left hyI
          refine ⟨y, Finset.mem_coe.2 hyM, ?_⟩
          have := hmatch y hy (p y) (Finset.mem_union_left _ (hp y hyI).1) x hx (hp y hyI).2
            hadj.symm
          rw [this, Sym2.eq_swap]
        · have hxM : x ∈ M := (Finset.mem_union.1 hx).resolve_left hxI
          refine ⟨x, Finset.mem_coe.2 hxM, ?_⟩
          have := hmatch x hx (p x) (Finset.mem_union_left _ (hp x hxI).1) y hy (hp x hxI).2 hadj
          rw [this]
  · intro v hv
    rw [Finset.mem_union, not_or] at hv
    obtain ⟨hvI, hvM⟩ := hv
    obtain ⟨x, hxI, hvx⟩ := hmaxI v hvI
    by_contra hlt
    have hlt' := not_le.1 hlt
    have hone : ∀ u, u ∈ I ∪ M → G.Adj v u → u = x := by
      intro u hu hvu
      have h1 : {u | u ∈ I ∪ M ∧ G.Adj v u}.ncard ≤ 1 := by omega
      rw [Set.ncard_le_one] at h1
      exact h1 u ⟨hu, hvu⟩ x ⟨Finset.mem_union_left _ hxI, hvx⟩
    by_cases hxM : ∃ u ∈ M, G.Adj x u
    · obtain ⟨u, huM, hxu⟩ := hxM
      have huI : u ∉ I := hMI u huM
      have huv : u ≠ v := fun h => hvM (h ▸ huM)
      have key : ∀ y, y ∈ I → y ≠ x → ¬ G.Adj v y ∧ ¬ G.Adj u y := by
        intro y hy hyx
        exact ⟨fun h => hyx (hone y (Finset.mem_union_left _ hy) h),
          fun h => hyx (hmatch u (Finset.mem_union_right _ huM) y (Finset.mem_union_left _ hy)
            x (Finset.mem_union_left _ hxI) h hxu.symm)⟩
      have hvu' : ¬ G.Adj v u := fun h => huI ((hone u (Finset.mem_union_right _ huM) h) ▸ hxI)
      have hind : G.IsIndepSet ((insert u (insert v (I.erase x)) : Finset V) : Set V) := by
        intro a ha b hb hab hadj
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at ha hb
        rcases ha with ha | ha | ⟨hax, haI⟩ <;> rcases hb with hb | hb | ⟨hbx, hbI⟩
        · exact hab (ha.trans hb.symm)
        · rw [ha, hb] at hadj
          exact hvu' hadj.symm
        · rw [ha] at hadj
          exact (key b hbI hbx).2 hadj
        · rw [ha, hb] at hadj
          exact hvu' hadj
        · exact hab (ha.trans hb.symm)
        · rw [ha] at hadj
          exact (key b hbI hbx).1 hadj
        · rw [hb] at hadj
          exact (key a haI hax).2 hadj.symm
        · rw [hb] at hadj
          exact (key a haI hax).1 hadj.symm
        · exact hIind haI hbI hab hadj
      have hcard := hind.card_le_indepNum
      have hv1 : v ∉ I.erase x := fun h => hvI (Finset.mem_of_mem_erase h)
      have hu1 : u ∉ insert v (I.erase x) := by
        rw [Finset.mem_insert, not_or]
        exact ⟨huv, fun h => huI (Finset.mem_of_mem_erase h)⟩
      rw [Finset.card_insert_of_notMem hu1, Finset.card_insert_of_notMem hv1,
        Finset.card_erase_of_mem hxI] at hcard
      have : 1 ≤ I.card := Finset.card_pos.2 ⟨x, hxI⟩
      omega
    · have hnbr : ∀ w, w ∈ I ∪ M → G.Adj x w → False := by
        intro w hw hxw
        rcases Finset.mem_union.1 hw with hwI | hwM
        · exact hIind hxI hwI (G.ne_of_adj hxw) hxw
        · exact hxM ⟨w, hwM, hxw⟩
      have hP' : P (insert v M) := by
        refine ⟨Finset.disjoint_insert_left.2 ⟨hvI, hdisj⟩, ?_⟩
        intro a ha b hb c hc hab hac
        have hmem : ∀ w, w ∈ I ∪ insert v M ↔ w = v ∨ w ∈ I ∪ M := by
          intro w
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        rw [hmem] at ha
        rw [hmem] at hb
        rw [hmem] at hc
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
        · exact hb.trans hc.symm
        · rw [ha, hb] at hab
          exact (G.irrefl hab).elim
        · rw [ha, hc] at hac
          exact (G.irrefl hac).elim
        · rw [ha] at hab hac
          exact (hone _ hb hab).trans (hone _ hc hac).symm
        · exact hb.trans hc.symm
        · rw [hb] at hab
          have := hone _ ha hab.symm
          rw [this] at hac
          exact (hnbr _ hc hac).elim
        · rw [hc] at hac
          have := hone _ ha hac.symm
          rw [this] at hab
          exact (hnbr _ hb hab).elim
        · exact hmatch a ha b hb c hc hab hac
      have := hMmax (insert v M) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP'⟩)
      rw [Finset.card_insert_of_notMem hvM] at this
      omega

end P220800117

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_00117.main := by
  intro V _ G k
  constructor
  · intro h
    subst h
    refine ⟨P220800117.exists_ais G, fun k' hk' hS => ?_⟩
    obtain ⟨S, hS⟩ := hS
    obtain ⟨T, hT, hc⟩ := P220800117.indep_of_ais G k' S hS
    have := hT.card_le_indepNum
    omega
  · rintro ⟨⟨S, hS⟩, hmax⟩
    obtain ⟨T, hT, hc⟩ := P220800117.indep_of_ais G k S hS
    have h1 := hT.card_le_indepNum
    refine le_antisymm ?_ (by omega)
    by_contra hlt
    exact hmax _ (not_le.1 hlt) (P220800117.exists_ais G)
