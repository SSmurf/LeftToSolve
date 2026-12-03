import OMAStatements.S_mo_321982
import Mathlib

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_321982.main := by
  intro X _ _ _ hcont D hD hdisc
  by_contra hDc
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense X
  have hcl : ∀ A : Set D, IsClosed (Subtype.val '' A) := fun A =>
    hD.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete A)
  have hsep : ∀ A : Set D, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Subtype.val '' A ⊆ U ∧
      Subtype.val '' Aᶜ ⊆ V ∧ Disjoint U V := by
    intro A
    have hdj : Disjoint (Subtype.val '' A) (Subtype.val '' Aᶜ) :=
      (Set.disjoint_image_iff Subtype.val_injective).mpr disjoint_compl_right
    exact normal_separation (hcl A) (hcl Aᶜ) hdj
  choose U V hU hV hAU hAV hUV using hsep
  have hsub : ∀ A B : Set D, {q : S | q.1 ∈ U A} = {q : S | q.1 ∈ U B} → A ⊆ B := by
    intro A B hAB x hxA
    by_contra hxB
    have h1 : x.1 ∈ U A := hAU A ⟨x, hxA, rfl⟩
    have h2 : x.1 ∈ V B := hAV B ⟨x, hxB, rfl⟩
    obtain ⟨q, ⟨hq1, hq2⟩, hqS⟩ := hSd.inter_open_nonempty (U A ∩ V B) ((hU A).inter (hV B))
      ⟨x.1, h1, h2⟩
    have h3 : (⟨q, hqS⟩ : S) ∈ {q : S | q.1 ∈ U A} := hq1
    rw [hAB] at h3
    exact Set.disjoint_left.mp (hUV B) h3 hq2
  have hinj : Function.Injective (fun A : Set D => {q : S | q.1 ∈ U A}) := by
    intro A B hAB
    exact Set.Subset.antisymm (hsub A B hAB) (hsub B A hAB.symm)
  have h1 : #(Set D) ≤ #(Set S) := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set, Cardinal.mk_set] at h1
  have h2 : #S ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hSc
  have h3 : ℵ₀ < #D := by
    rw [← not_le, Cardinal.le_aleph0_iff_set_countable]
    exact hDc
  have h4 : Cardinal.aleph 1 ≤ #D := Cardinal.aleph_one_le_iff.mpr h3
  have two_ne : (2 : Cardinal.{0}) ≠ 0 := two_ne_zero
  have h5 : (2 : Cardinal.{0}) ^ Cardinal.aleph 1 ≤ 2 ^ Cardinal.aleph0 :=
    (Cardinal.power_le_power_left two_ne h4).trans (h1.trans (Cardinal.power_le_power_left two_ne h2))
  exact absurd hcont (not_lt.mpr h5)
