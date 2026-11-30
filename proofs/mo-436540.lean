import OMAStatements.S_mo_436540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436540.main := by
  intro R _
  constructor
  · rintro ⟨n, f, hf⟩
    refine ⟨n, fun i => f (MvPolynomial.X i), fun B _ g h hx => hf B g h ?_⟩
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => hx i)
    exact RingHom.congr_fun (RingHom.ext_int ((g.comp f).comp MvPolynomial.C) ((h.comp f).comp MvPolynomial.C)) r
  · rintro ⟨n, x, hx⟩
    refine ⟨n, MvPolynomial.eval₂Hom (Int.castRingHom R) x, fun B _ g h hgh => hx B g h fun i => ?_⟩
    have := RingHom.congr_fun hgh (MvPolynomial.X i)
    simpa using this
