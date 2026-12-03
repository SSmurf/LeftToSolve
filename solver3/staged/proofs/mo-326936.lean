import OMAStatements.S_mo_326936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326936.main := by
  intro V _ _ G _ w
  set N := Finset.univ.sup fun x => w x + ∑ u ∈ G.neighborFinset x, w u with hN
  have hNx : ∀ x, w x + ∑ u ∈ G.neighborFinset x, w u ≤ N := fun x =>
    Finset.le_sup (f := fun x => w x + ∑ u ∈ G.neighborFinset x, w u) (Finset.mem_univ x)
  have key : ∀ S : Finset V, ∃ c : V → Finset ℕ, (∀ v ∈ S, (c v).card = w v) ∧
      (∀ v ∉ S, c v = ∅) ∧ (∀ u v, G.Adj u v → Disjoint (c u) (c v)) ∧
      ∀ v, c v ⊆ Finset.range N := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨c, h1, h2, h3, h4⟩ := ih
      have hcard : ∀ u, (c u).card ≤ w u := by
        intro u
        by_cases hu : u ∈ S
        · exact (h1 u hu).le
        · rw [h2 u hu]
          simp
      set used := (G.neighborFinset a).biUnion c with hused
      have hused_card : used.card ≤ ∑ u ∈ G.neighborFinset a, w u :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => hcard u)
      have havail : w a ≤ (Finset.range N \ used).card := by
        have h5 := Finset.le_card_sdiff used (Finset.range N)
        rw [Finset.card_range] at h5
        have h6 := hNx a
        omega
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq havail
      have hdis : ∀ v, G.Adj a v → Disjoint T (c v) := by
        intro v hav
        have hsub : c v ⊆ used :=
          Finset.subset_biUnion_of_mem c ((G.mem_neighborFinset a v).2 hav)
        exact Finset.disjoint_of_subset_left hT
          (Finset.disjoint_of_subset_right hsub Finset.sdiff_disjoint)
      refine ⟨Function.update c a T, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · simp [hTc]
        · have hva : v ≠ a := fun h => ha (h ▸ hv)
          rw [Function.update_of_ne hva]
          exact h1 v hv
      · intro v hv
        have hva : v ≠ a := fun h => hv (h ▸ Finset.mem_insert_self _ _)
        rw [Function.update_of_ne hva]
        exact h2 v (fun h => hv (Finset.mem_insert_of_mem h))
      · intro u v huv
        by_cases hu : u = a
        · subst hu
          rw [Function.update_self, Function.update_of_ne huv.ne']
          exact hdis v huv
        · by_cases hv : v = a
          · subst hv
            rw [Function.update_self, Function.update_of_ne hu]
            exact (hdis u huv.symm).symm
          · rw [Function.update_of_ne hu, Function.update_of_ne hv]
            exact h3 u v huv
      · intro v
        by_cases hv : v = a
        · subst hv
          rw [Function.update_self]
          exact hT.trans Finset.sdiff_subset
        · rw [Function.update_of_ne hv]
          exact h4 v
  obtain ⟨c, h1, -, h3, h4⟩ := key Finset.univ
  exact ⟨c, fun v => h1 v (Finset.mem_univ v), h3, h4⟩
