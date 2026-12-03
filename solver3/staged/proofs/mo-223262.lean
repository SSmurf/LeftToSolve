import OMAStatements.S_mo_223262
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223262.main) := by
  intro h
  have htop : (@Pi.topologicalSpace ℝ (fun _ => Bool) (fun _ => (⊤ : TopologicalSpace Bool))) = ⊤ := by
    unfold Pi.topologicalSpace
    simp [induced_top]
  have hsepX : @TopologicalSpace.SeparableSpace Bool ⊤ :=
    @TopologicalSpace.SeparableSpace.mk Bool ⊤ ⟨Set.univ, Set.countable_univ, @dense_univ _ ⊤⟩
  have hsep : @TopologicalSpace.SeparableSpace (ℝ → Bool)
      (@Pi.topologicalSpace ℝ (fun _ => Bool) (fun _ => (⊤ : TopologicalSpace Bool))) := by
    rw [htop]
    refine @TopologicalSpace.SeparableSpace.mk _ ⊤ ⟨{fun _ => false}, Set.countable_singleton _, ?_⟩
    rw [@dense_iff_inter_open _ ⊤]
    intro U hU hne
    rw [TopologicalSpace.isOpen_top_iff] at hU
    rcases hU with rfl | rfl
    · exact absurd hne Set.not_nonempty_empty
    · exact ⟨_, trivial, rfl⟩
  have := (@h ℝ Bool ⊤ hsepX ⟨true, false, by decide⟩).1 hsep
  exact not_countable this
