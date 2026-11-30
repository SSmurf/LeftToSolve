import OMAStatements.S_mo_284464
import Mathlib

open scoped TensorProduct

namespace OMA.Aux284464

open OMA.S_mo_284464

variable (R : Type) {M I : Type} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq I]
  (N : I → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- The diagonal embedding of the product into the power of the product. -/
noncomputable def jj : (∀ i, N i) →ₗ[R] (I → (∀ i, N i)) :=
  LinearMap.pi fun i => (LinearMap.single R N i).comp (LinearMap.proj i)

/-- Its retraction. -/
noncomputable def rho : (I → (∀ i, N i)) →ₗ[R] (∀ i, N i) :=
  LinearMap.pi fun i =>
    (LinearMap.proj i : (∀ i, N i) →ₗ[R] N i).comp
      (LinearMap.proj i : (I → (∀ i, N i)) →ₗ[R] (∀ i, N i))

lemma rho_jj : (rho R N).comp (jj R N) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun i => ?_
  simp [rho, jj]

lemma key (x : M ⊗[R] (∀ i, N i)) (i : I) :
    comparison (R := R) (M := M) (fun _ : I => (∀ i, N i))
        (TensorProduct.map LinearMap.id (jj R N) x) i
      = TensorProduct.map LinearMap.id (LinearMap.single R N i)
          (comparison (R := R) (M := M) N x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m x => simp [comparison, jj]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end OMA.Aux284464

open OMA.Aux284464 OMA.S_mo_284464 in
theorem OMA.solution : type_of% @OMA.S_mo_284464.main := by
  intro R M I _ _ _
  classical
  constructor
  · intro h N _ _
    have hP := h (∀ i, N i)
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : comparison (R := R) (M := M) (fun _ : I => (∀ i, N i))
        (TensorProduct.map LinearMap.id (jj R N) x) = 0 := by
      funext i
      rw [key, hx]
      simp
    have h2 := (injective_iff_map_eq_zero _).1 hP _ h1
    have h3 : TensorProduct.map LinearMap.id (rho R N)
        (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (jj R N) x) = x := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, rho_jj]
      simp
    rw [← h3, h2, map_zero]
  · intro h P _ _
    exact h (fun _ => P)
