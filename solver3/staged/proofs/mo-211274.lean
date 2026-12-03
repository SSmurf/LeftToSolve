import OMAStatements.S_mo_211274
import Mathlib

namespace OMA.S_mo_211274.Proof

open OMA.S_mo_211274 Matrix
open scoped ComplexOrder

/-- The vector `e₀₀ + e₁₁`. -/
def v : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- The test vector `e₀₁ - e₁₀`. -/
def w : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

theorem notCP : ¬ (∀ (k : ℕ) (A : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℂ),
    A.PosSemidef → (amplify (fun B : Matrix (Fin 2) (Fin 2) ℂ => Bᴴ) A).PosSemidef) := by
  intro h
  have h1 := (h 2 (vecMulVec v (star v)) (posSemidef_vecMulVec_self_star v)).dotProduct_mulVec_nonneg w
  have h2 : star w ⬝ᵥ ((amplify (fun B : Matrix (Fin 2) (Fin 2) ℂ => Bᴴ)
      (vecMulVec v (star v))) *ᵥ w) = -2 := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, amplify, vecMulVec_apply,
      v, w, conjTranspose, Matrix.map, transpose]
    norm_num
  rw [h2] at h1
  have := (Complex.le_def.1 h1).1
  norm_num at this

end OMA.S_mo_211274.Proof

open OMA.S_mo_211274 OMA.S_mo_211274.Proof Matrix ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_211274.main := by
  refine ⟨2, 2, fun B => Bᴴ, fun A hA => hA.conjTranspose, fun A hA => ?_, notCP, ?_, ?_⟩
  · exact (isHermitian_conjTranspose_iff).2 hA
  · rintro ⟨L, hL⟩
    have h1 := hL (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [map_smul, hL 1] at h1
    have h2 := congrFun (congrFun h1 0) 0
    simp at h2
    have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination h2
    simp at h3
  · refine ⟨!![1, 0; 0, 0], fun c hc => ?_⟩
    have h1 := congrFun (congrFun hc 0) 0
    have h2 := congrFun (congrFun hc 1) 1
    simp at h1 h2
    rw [← h1] at h2
    exact zero_ne_one h2
