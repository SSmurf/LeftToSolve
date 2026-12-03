import OMAStatements.S_mo_363806
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_363806.main := by
  refine ⟨⟨⟨⟩⟩, (Functor.const _).obj PEmpty,
    { app := fun X => TypeCat.ofHom (fun x : PEmpty => x.elim), naturality := ?_ }, ?_, ?_, ?_⟩
  · intro X Y f; ext x; exact PEmpty.elim x
  · intro X x; exact PEmpty.elim x
  · exact ⟨{ preimage := fun {X Y} _ => Discrete.eqToHom (Subsingleton.elim _ _)
             map_preimage := fun f => by ext x; exact PEmpty.elim x
             preimage_map := fun f => Subsingleton.elim _ _ }⟩
  · intro h
    have hT : IsTerminal (⟨⟨⟩⟩ : Discrete PUnit) :=
      IsTerminal.ofUniqueHom (fun X => Discrete.eqToHom (Subsingleton.elim _ _))
        (fun X m => Subsingleton.elim _ _)
    have := IsTerminal.isTerminalObj ((Functor.const (Discrete PUnit)).obj PEmpty) _ hT
    exact PEmpty.elim ((this.from PUnit) PUnit.unit)
