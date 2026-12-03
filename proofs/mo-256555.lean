import OMAStatements.S_mo_256555
import Mathlib

open OMA.S_mo_256555 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256555.main) := by
  intro h
  have h1 := h (1 / 4) (by norm_num) (by norm_num) 1 {0} ∅
  rw [if_neg (by decide)] at h1
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => true, fun _ => false} := by
    decide
  unfold OMA.S_mo_256555.inner OMA.S_mo_256555.parity at h1
  rw [huniv, Finset.sum_pair (by decide)] at h1
  simp at h1
  norm_num at h1
