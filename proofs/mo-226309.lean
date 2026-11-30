import OMAStatements.S_mo_226309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226309.main := by
  intro α hα P hP hrec j hj
  have h1 := hrec j hj
  have h2 : 0 ≤ ∑ i ∈ Finset.Icc (j + 1) (2 * j + 1), P i := Finset.sum_nonneg fun i _ => hP i
  nlinarith [hP j]
