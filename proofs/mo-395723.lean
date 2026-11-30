import OMAStatements.S_mo_395723
import Mathlib

open OMA.S_mo_395723 in
theorem OMA.solution : type_of% @OMA.S_mo_395723.main := by
  have hev : ∀ (a b : ℂ) (i : Fin 2) (p : Polynomial ℂ),
      ev a b (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) p)
        = Polynomial.aeval (![a, b] i) p := by
    intro a b i p
    show (MvPolynomial.aeval (R := ℂ) ![a, b]) (Polynomial.aeval (MvPolynomial.X i) p) = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  refine ⟨?_, fun p => ?_, fun p => ?_⟩
  · intro h
    have := congrArg (fun f => f (MvPolynomial.X 0 * MvPolynomial.X 1)) h
    simp [L, ev] at this
  · simp only [L, LinearMap.add_apply, LinearMap.sub_apply, hev]
    simp
  · simp only [L, LinearMap.add_apply, LinearMap.sub_apply, hev]
    simp
