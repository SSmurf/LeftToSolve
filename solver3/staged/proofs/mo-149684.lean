import OMAStatements.S_mo_149684
import Mathlib

namespace OMA.S_mo_149684.Proof

open Set
open scoped Matroid

theorem set_eq {α : Type*} (E C : Set α) (e : α) (heC : e ∈ C) (hCE : C ⊆ E) :
    insert e (E \ C) = E \ (C \ {e}) := by
  ext x
  simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hCE heC, fun h => h.2 rfl⟩
    · exact ⟨h1, fun h => h2 h.1⟩
  · rintro ⟨h1, h2⟩
    by_cases hx : x = e
    · exact Or.inl hx
    · exact Or.inr ⟨h1, fun hxC => h2 ⟨hxC, hx⟩⟩

theorem circ_span {α : Type*} (N : Matroid α) (C : Set α) (hne : C.Nonempty) (hCE : C ⊆ N.E)
    (h : ∀ e ∈ C, N.IsBase (C \ {e})) : N.IsCircuit C ∧ N.Spanning C := by
  obtain ⟨e, he⟩ := hne
  have hB := h e he
  have hdep : N.Dep C := by
    refine ⟨fun hI => ?_, hCE⟩
    have heq := hB.eq_of_subset_indep hI sdiff_subset
    rw [← heq] at he
    exact he.2 rfl
  refine ⟨?_, hB.spanning.superset sdiff_subset hCE⟩
  exact Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.2
    ⟨hdep, fun f hf => (h f hf).indep⟩

end OMA.S_mo_149684.Proof

open Set OMA.S_mo_149684.Proof in
open scoped Matroid in
theorem OMA.solution : type_of% @OMA.S_mo_149684.main := by
  intro α M
  constructor
  · rintro ⟨C, hc, hs, hc', hs'⟩
    refine ⟨C, hc.nonempty, hc.subset_ground, fun e he =>
      ⟨(hc.sdiff_singleton_isBasis he).isBase_of_spanning hs, ?_⟩⟩
    have hb' : M✶.IsBase (C \ {e}) := (hc'.sdiff_singleton_isBasis he).isBase_of_spanning hs'
    rw [set_eq M.E C e he hc.subset_ground]
    exact (Matroid.dual_isBase_iff'.1 hb').1
  · rintro ⟨C, hne, hCE, h⟩
    obtain ⟨h1, h2⟩ := circ_span M C hne hCE (fun e he => (h e he).1)
    obtain ⟨h3, h4⟩ := circ_span M✶ C hne hCE (fun e he =>
      Matroid.dual_isBase_iff'.2 ⟨by rw [← set_eq M.E C e he hCE]; exact (h e he).2,
        sdiff_subset.trans hCE⟩)
    exact ⟨C, h1, h2, h3, h4⟩
