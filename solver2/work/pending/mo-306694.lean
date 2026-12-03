import OMAStatements.S_mo_306694
import Mathlib

namespace OMA.Aux306694
open OMA.S_mo_306694

instance decHL (a b n : ℕ) : Decidable (HasLength a b n) := by
  unfold HasLength; infer_instance

lemma key1 : ∀ j : Fin 5, ∀ a < recA j, ∀ b < a, 0 < b → ¬ HasLength a b (j + 2) := by
  decide +kernel

lemma key2 : ∀ j : Fin 5, 0 < recB j ∧ recB j < recA j ∧ HasLength (recA j) (recB j) (j + 2) := by
  decide +kernel

lemma key3 : ∀ j : Fin 5, ∀ b < recB j, 0 < b → ¬ HasLength (recA j) b (j + 2) := by
  decide +kernel

end OMA.Aux306694

open OMA.S_mo_306694 OMA.Aux306694 in
theorem OMA.solution : type_of% @OMA.S_mo_306694.main := by
  intro j
  obtain ⟨h0, h1, h2⟩ := key2 j
  refine ⟨⟨⟨recB j, h0, h1, h2⟩, ?_⟩, ⟨⟨h0, h1, h2⟩, ?_⟩⟩
  · rintro a ⟨b, hb0, hba, hl⟩
    by_contra h
    exact key1 j a (not_le.mp h) b hba hb0 hl
  · rintro b ⟨hb0, -, hl⟩
    by_contra h
    exact key3 j b (not_le.mp h) hb0 hl
