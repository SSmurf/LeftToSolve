import OMAStatements.S_mo_260356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260356.main := by
  intro V W G H
  refine ⟨fun a => ⟨Equiv.prodCongr a.1.toEquiv a.2.toEquiv, ?_⟩, ?_, ?_, ?_⟩
  · intro x y
    exact and_congr a.1.map_rel_iff a.2.map_rel_iff
  · intro a x y; rfl
  · intro a b; ext ⟨x, y⟩ <;> rfl
  · rintro ⟨v⟩ ⟨w⟩ a b hab
    have h : ∀ x y, (a.1 x, a.2 y) = (b.1 x, b.2 y) := fun x y =>
      congrArg (fun f : OMA.S_mo_260356.tensorGraph G H ≃g OMA.S_mo_260356.tensorGraph G H => f (x, y)) hab
    refine Prod.ext ?_ ?_
    · ext x; exact (Prod.ext_iff.mp (h x w)).1
    · ext y; exact (Prod.ext_iff.mp (h v y)).2
