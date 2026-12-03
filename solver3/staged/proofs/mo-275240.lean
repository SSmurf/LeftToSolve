import OMAStatements.S_mo_275240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275240.main := by
  intro V G
  refine ⟨?_, ?_⟩
  · intro v p
    simp
  · intro hc v p
    have heven := SimpleGraph.two_colorable_iff_forall_loop_even.1 hc v p
    have h1 : (p.edges.map (fun _ => (-1 : ℤ))) = List.replicate p.length (-1) := by
      rw [List.map_const', SimpleGraph.Walk.length_edges]
    rw [h1, List.prod_replicate]
    exact heven.neg_one_pow
