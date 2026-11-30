import OMAStatements.S_mo_271198
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_271198.main := by
  refine ⟨PUnit.{1}, inferInstance, PUnit.{1}, inferInstance, Type, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    (Functor.const PUnit.{1}).obj PUnit.{1}, 𝟭 PUnit.{1}, ?_, ?_, inferInstance, inferInstance,
    (Functor.const PUnit.{1}).obj PUnit.{1}, (Functor.const PUnit.{1}).obj PUnit.{1},
    (Functor.leftUnitor _).inv, (Functor.leftUnitor _).hom, inferInstance, inferInstance,
    ⟨Iso.refl _⟩⟩
  · constructor
    intro X Y f
    exact ⟨eqToHom (Subsingleton.elim _ _), by ext x; exact (Subsingleton.elim (α := PUnit.{1}) _ _)⟩
  · constructor
    intro X Y f g _
    exact Subsingleton.elim _ _
