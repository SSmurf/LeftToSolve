import OMAStatements.S_arxiv_1801_05674
import Mathlib

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_05674.main) := by
  intro h
  have h1 := h ℚ ℚ ⟨inferInstance, inferInstance⟩
  have hj : Ring.jacobson ℚ = ⊥ := IsSemisimpleRing.jacobson_eq_bot ℚ
  have hz : Limits.IsZero (ModuleCat.of ℚ (↥(Ring.jacobson ℚ))) := by
    have : Subsingleton (↥(Ring.jacobson ℚ)) := by rw [hj]; infer_instance
    exact ModuleCat.isZero_of_subsingleton _
  rw [(injectiveDimension_eq_bot_iff _).2 hz] at h1
  have h2 : projectiveDimension (ModuleCat.of ℚ ℚ) ≤ OMA.S_arxiv_1801_05674.leftGlobalDimension ℚ :=
    le_iSup (fun M : ModuleCat.{0} ℚ => projectiveDimension M) (ModuleCat.of ℚ ℚ)
  rw [← h1, le_bot_iff, projectiveDimension_eq_bot_iff] at h2
  have h3 : Subsingleton ℚ := ModuleCat.isZero_of_iff_subsingleton.1 h2
  exact absurd (h3.elim (0 : ℚ) 1) zero_ne_one
