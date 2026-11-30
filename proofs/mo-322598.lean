import OMAStatements.S_mo_322598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (fun z => z ≤ x), fun x y => ⟨fun h => ?_, fun h z hz => ?_⟩⟩
  · have : x ∈ Finset.univ.filter (fun z => z ≤ y) := h (by simp)
    simpa using this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans h
