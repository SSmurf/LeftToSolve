import OMAStatements.S_mo_441614
import Mathlib

namespace OMA.S_mo_441614.Proof

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits

lemma type_complete.{w} : IsIdempotentComplete (Type w) := by
  rw [isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intros
  infer_instance

end OMA.S_mo_441614.Proof

open CategoryTheory CategoryTheory.Idempotents in
theorem OMA.solution : type_of% @OMA.S_mo_441614.main := by
  intro C _
  have := OMA.S_mo_441614.Proof.type_complete
  exact ⟨inferInstance, inferInstance⟩
