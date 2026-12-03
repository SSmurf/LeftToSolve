import OMAStatements.S_mo_159342
import Mathlib

open OMA.S_mo_159342 in
theorem OMA.solution : type_of% @OMA.S_mo_159342.main := by
  intro A B C k1 _ _ _ _ _
  convert MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (grid A B C ≃g grid A B C)
    (Set.powersetCard ((Fin A × Fin B) × Fin C) k1)
