import OMAStatements.S_mo_406751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  simp only [Multiset.map_id']
  have hv := Finset.image_val_of_injOn (s := S) (f := π) π.injective.injOn
  constructor
  · intro h
    apply Finset.val_injective
    rw [hv, ← h]
  · intro h
    rw [h] at hv
    exact hv
