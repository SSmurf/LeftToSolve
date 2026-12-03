import OMAStatements.S_mo_491660
import Mathlib

open FirstOrder

theorem OMA.solution : type_of% @OMA.S_mo_491660.main := by
  constructor
  · let _ := Ring.compatibleRingOfRing (AlgebraicClosure ℚ)
    let _ := Ring.compatibleRingOfRing (AlgebraicClosure (RatFunc ℚ))
    exact (FirstOrder.Field.ACF_isComplete (Or.inr rfl)).models_elementarily_equivalent _ _
  · refine ⟨fun e => ?_⟩
    obtain ⟨P, hP, hPy⟩ := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic
      (e.symm (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) RatFunc.X))
    rw [Polynomial.aeval_def] at hPy
    have h1 := congrArg (e : AlgebraicClosure ℚ →+* AlgebraicClosure (RatFunc ℚ)) hPy
    rw [Polynomial.hom_eval₂, map_zero] at h1
    have hcomp : ∀ f : ℚ →+* AlgebraicClosure (RatFunc ℚ),
        f = (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ))).comp RatFunc.C :=
      fun f => Subsingleton.elim _ _
    have hey : (e : AlgebraicClosure ℚ →+* AlgebraicClosure (RatFunc ℚ))
        (e.symm (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) RatFunc.X)) =
        algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) RatFunc.X := e.apply_symm_apply _
    rw [hey, hcomp (RingHom.comp _ _), ← Polynomial.hom_eval₂] at h1
    have h2 : P.eval₂ RatFunc.C (RatFunc.X : RatFunc ℚ) = 0 :=
      (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ))).injective (by rw [h1, map_zero])
    have htr := @RatFunc.transcendental_X ℚ _ _
    apply htr
    refine ⟨P, hP, ?_⟩
    refine Eq.trans ?_ h2
    rw [← RatFunc.algebraMap_eq_C]
    rfl
