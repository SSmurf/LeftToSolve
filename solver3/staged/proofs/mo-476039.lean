import OMAStatements.S_mo_476039
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_476039.main := by
  intro T _ _ _ _ _ _ _ D _
  refine ⟨?_, ?_⟩
  · intro Z M Y t g ht
    obtain ⟨ψ, hψ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction
      (W := D.trW) (MorphismProperty.LeftFraction.mk g t ht)
    exact ⟨ψ.X', ψ.s, ψ.f, ψ.hs, hψ.symm⟩
  · intro W Z M s h hs
    obtain ⟨ψ, hψ⟩ := MorphismProperty.HasLeftCalculusOfFractions.exists_leftFraction
      (W := D.trW) (MorphismProperty.RightFraction.mk s hs h)
    exact ⟨ψ.Y', ψ.s, ψ.f, ψ.hs, hψ⟩
