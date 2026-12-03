import OMAStatements.S_mo_315973
import Mathlib

namespace OMA.Aux315973

theorem miss (p : ℕ) [NeZero p] (g : Fin (p - 1) → ZMod p) : ∃ c : ZMod p, ∀ a, c ≠ g a := by
  by_contra h
  push_neg at h
  have hs : Function.Surjective g := fun c => by
    obtain ⟨a, ha⟩ := h c
    exact ⟨a, ha.symm⟩
  have h1 := Fintype.card_le_of_surjective g hs
  rw [ZMod.card, Fintype.card_fin] at h1
  have h2 := NeZero.pos p
  omega

end OMA.Aux315973

open OMA.Aux315973 OMA.S_mo_315973 in
theorem OMA.solution : type_of% @OMA.S_mo_315973.main := by
  intro p hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n _ f
    choose z hz using fun i : Fin n => miss p (fun a => f (finProdFinEquiv (a, i)))
    refine ⟨z, fun j => ?_⟩
    have e : ∑ i : Fin n, basisFamily p n j i * z i = z (finProdFinEquiv.symm j).2 := by
      simp [basisFamily, Pi.single_apply]
    rw [e]
    have := hz (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
    rw [show ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2) = finProdFinEquiv.symm j from rfl,
      Equiv.apply_symm_apply] at this
    exact this
  · refine ⟨fun _ _ => 1, fun f => ?_⟩
    obtain ⟨c, hc⟩ := miss p f
    exact ⟨fun _ => c, fun j => by simpa using hc j⟩
  · intro N hN v hstar
    obtain ⟨z, hz⟩ := hstar (fun j => v j 0 * ((j : ℕ) : ZMod p))
    have hlt : (z 0).val < N := lt_of_lt_of_le (ZMod.val_lt _) hN
    apply hz ⟨(z 0).val, hlt⟩
    simp
