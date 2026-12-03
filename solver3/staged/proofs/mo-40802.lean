import OMAStatements.S_mo_40802
import Mathlib

namespace OMA.S_mo_40802.Proof
open OMA.S_mo_40802 Matrix

theorem p1 {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (v u : n → R)
    (hv : A.mulVec v = 0) (hu : Matrix.vecMul u A = 0) (huv : dotProduct u v = 1)
    (hdet : IsUnit (A + Matrix.vecMulVec v u).det) :
    IsGroupInverse A ((A + Matrix.vecMulVec v u)⁻¹ - Matrix.vecMulVec v u) ∧
    ∀ Y, IsGroupInverse A Y → Y = (A + Matrix.vecMulVec v u)⁻¹ - Matrix.vecMulVec v u := by
  have AE : A * vecMulVec v u = 0 := by rw [Matrix.mul_vecMulVec, hv, Matrix.zero_vecMulVec]
  have EA : vecMulVec v u * A = 0 := by rw [Matrix.vecMulVec_mul, hu, Matrix.vecMulVec_zero]
  have EE : vecMulVec v u * vecMulVec v u = vecMulVec v u := by
    rw [Matrix.vecMulVec_mul_vecMulVec, huv, one_smul]
  generalize vecMulVec v u = E at *
  have hA : A = (A + E) - E := by abel
  generalize hM : A + E = M at *
  have ME : M * E = E := by rw [← hM, add_mul, AE, EE, zero_add]
  have EM : E * M = E := by rw [← hM, mul_add, EA, EE, zero_add]
  have MiM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hdet
  have MMi : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have MiE : M⁻¹ * E = E := by
    calc M⁻¹ * E = M⁻¹ * (M * E) := by rw [ME]
      _ = E := by rw [← Matrix.mul_assoc, MiM, Matrix.one_mul]
  have EMi : E * M⁻¹ = E := by
    calc E * M⁻¹ = (E * M) * M⁻¹ := by rw [EM]
      _ = E := by rw [Matrix.mul_assoc, MMi, Matrix.mul_one]
  have AMi : A * M⁻¹ = 1 - E := by rw [hA, sub_mul, MMi, EMi]
  have MiA : M⁻¹ * A = 1 - E := by rw [hA, mul_sub, MiM, MiE]
  have AX : A * (M⁻¹ - E) = 1 - E := by rw [mul_sub, AMi, AE, sub_zero]
  have XA : (M⁻¹ - E) * A = 1 - E := by rw [sub_mul, MiA, EA, sub_zero]
  have g1 : A * (M⁻¹ - E) * A = A := by rw [AX, sub_mul, one_mul, EA, sub_zero]
  have g2 : (M⁻¹ - E) * A * (M⁻¹ - E) = M⁻¹ - E := by
    rw [XA, sub_mul, one_mul, mul_sub, EMi, EE, sub_self, sub_zero]
  have g3 : A * (M⁻¹ - E) = (M⁻¹ - E) * A := by rw [AX, XA]
  refine ⟨⟨g1, g2, g3⟩, ?_⟩
  rintro Y ⟨h1, h2, h3⟩
  generalize M⁻¹ - E = X at *
  have key : A * X = Y * A := by
    calc A * X = A * Y * A * X := by rw [h1]
      _ = Y * A * (X * A) := by rw [Matrix.mul_assoc (A * Y) A X, h3, g3]
      _ = Y * (A * X * A) := by simp only [Matrix.mul_assoc]
      _ = Y * A := by rw [g1]
  calc Y = Y * A * Y := h2.symm
    _ = Y * (A * Y) := Matrix.mul_assoc _ _ _
    _ = Y * (Y * A) := by rw [h3]
    _ = Y * (A * X) := by rw [key]
    _ = Y * A * X := (Matrix.mul_assoc _ _ _).symm
    _ = A * X * X := by rw [key]
    _ = X * A * X := by rw [g3]
    _ = X := g2

theorem p2 {n K : Type} [Fintype n] [DecidableEq n] [Field K] (A : Matrix n n K) (v u : n → K)
    (hker : ∀ x, A.mulVec x = 0 → ∃ c : K, x = c • v)
    (hu : Matrix.vecMul u A = 0) (huv : dotProduct u v = 1) :
    IsUnit (A + Matrix.vecMulVec v u).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : (A + vecMulVec v u) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  obtain ⟨z, hz⟩ : ∃ z, z = x - y := ⟨_, rfl⟩
  rw [← hz] at h0
  have h1 : A *ᵥ z + (u ⬝ᵥ z) • v = 0 := by
    rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec] at h0
    simpa using h0
  have h2 : u ⬝ᵥ z = 0 := by
    have := congrArg (fun w => u ⬝ᵥ w) h1
    simp only [dotProduct_add, Matrix.dotProduct_mulVec, hu, zero_dotProduct, dotProduct_smul,
      huv, smul_eq_mul, mul_one, zero_add, dotProduct_zero] at this
    exact this
  rw [h2, zero_smul, add_zero] at h1
  obtain ⟨c, hc⟩ := hker z h1
  rw [hc, dotProduct_smul, huv, smul_eq_mul, mul_one] at h2
  rw [h2, zero_smul] at hc
  exact sub_eq_zero.1 (hz ▸ hc)

end OMA.S_mo_40802.Proof

open OMA.S_mo_40802 OMA.S_mo_40802.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_40802.main := by
  refine ⟨fun n R _ _ _ A v u hv hu huv hdet => p1 A v u hv hu huv hdet,
    fun n K _ _ _ A v u _ hker hu huv => p2 A v u hker hu huv, ?_⟩
  intro m P lam v u hPv huP huv hker
  have hv : (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - P).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hPv, sub_self]
  have hu : Matrix.vecMul u (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - P) = 0 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, huP, sub_self]
  have hk : ∀ x, (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - P).mulVec x = 0 → ∃ c : ℝ, x = c • v := by
    intro x hx
    apply hker
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx
    exact hx.symm
  have hdet := p2 _ v u hk hu huv
  exact ⟨hdet, p1 _ v u hv hu huv hdet⟩
