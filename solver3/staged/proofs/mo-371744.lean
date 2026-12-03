import OMAStatements.S_mo_371744
import Mathlib

namespace OMA.S_mo_371744.Proof

noncomputable def e (P : Type) [PartialOrder P] [Finite P] :
    {A : Set P // IsAntichain (· ≤ ·) A} ≃ LowerSet P where
  toFun A := lowerClosure A.1
  invFun L := ⟨{x | Maximal (· ∈ L) x}, setOfPred_maximal_antichain _⟩
  left_inv A := by
    apply Subtype.ext
    ext x
    exact A.2.maximal_mem_lowerClosure_iff_mem
  right_inv L := by
    apply le_antisymm
    · rw [lowerClosure_le]
      intro x hx
      exact hx.prop
    · intro x hx
      obtain ⟨b, hxb, hb⟩ := Finite.exists_le_maximal (p := (· ∈ L)) hx
      exact mem_lowerClosure.2 ⟨b, hb, hxb⟩

end OMA.S_mo_371744.Proof

open OMA.S_mo_371744.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_371744.main := by
  intro P _ _
  refine ⟨e P, fun A => rfl, fun A B => ?_⟩
  show lowerClosure A.1 ≤ lowerClosure B.1 ↔ _
  rw [lowerClosure_le]
  constructor
  · intro h x hx
    exact mem_lowerClosure.1 (h hx)
  · intro h x hx
    exact mem_lowerClosure.2 (h x hx)
