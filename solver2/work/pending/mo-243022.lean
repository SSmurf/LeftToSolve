import OMAStatements.S_mo_243022
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243022.main) := by
  intro h
  have h1 := @h Bool { mul := fun _ _ => false, mul_assoc := fun _ _ _ => rfl }
    (fun _ _ => true) (fun _ _ _ => rfl) (fun _ _ => rfl) true true true
  exact absurd (h1 : true = false) (by decide)
