import OMAStatements.S_mo_333146
import Mathlib

open OMA.S_mo_333146 in
theorem OMA.solution : type_of% @OMA.S_mo_333146.main := by
  intro p k hk
  refine ⟨?_, by ring⟩
  unfold f
  rw [(hk.add_one).neg_one_pow]
  simp [sub_neg_eq_add]
