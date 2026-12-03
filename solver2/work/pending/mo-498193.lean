import OMAStatements.S_mo_498193
import Mathlib

namespace OMA.Aux498193

theorem swapMat (R : Type) [CommRing R] :
    (Equiv.swap (0 : Fin 2) 1).permMatrix R = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_def]

theorem diagUnits {R : Type} [CommRing R] (U : Matrix (Fin 2) (Fin 2) R)
    (h : OMA.S_mo_498193.IsUpperUnit U) : IsUnit (U 0 0) ∧ IsUnit (U 1 1) := by
  obtain ⟨h0, hu⟩ := h
  have hd := (Matrix.isUnit_iff_isUnit_det U).1 hu
  rw [Matrix.det_fin_two, h0 1 0 (by decide), mul_zero, sub_zero] at hd
  exact IsUnit.mul_iff.1 hd

end OMA.Aux498193

open OMA.Aux498193 in
theorem OMA.solution : type_of% @OMA.S_mo_498193.main := by
  intro R _ _ _ M hM
  constructor
  · rintro ⟨U1, U2, σ, h1, h2, rfl⟩
    have d1 := diagUnits U1 h1
    have d2 := diagUnits U2 h2
    have e : (U1 * σ.permMatrix R * U2) 1 0 = U1 1 1 * U2 (σ 1) 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1.1 1 0 (by decide)]
    rw [e]
    by_cases hs : σ 1 = 0
    · right
      rw [hs]
      exact d1.2.mul d2.1
    · left
      have hs1 : σ 1 = 1 := Fin.eq_one_of_ne_zero _ hs
      rw [hs1, h2.1 1 0 (by decide), mul_zero]
  · rintro (h | h)
    · refine ⟨M, 1, 1, ⟨?_, hM⟩, ⟨?_, isUnit_one⟩, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
      · intro i j hij
        exact Matrix.one_apply_ne (ne_of_gt hij)
      · rw [Matrix.permMatrix_one, mul_one, mul_one]
    · obtain ⟨c, hc⟩ := h
      have hci : (↑c⁻¹ : R) * M 1 0 = 1 := by rw [← hc]; exact c.inv_mul
      have hdet := (Matrix.isUnit_iff_isUnit_det M).1 hM
      rw [Matrix.det_fin_two] at hdet
      refine ⟨!![(M 0 1 * M 1 0 - M 0 0 * M 1 1) * ↑c⁻¹, M 0 0 * ↑c⁻¹; 0, 1],
        !![M 1 0, M 1 1; 0, 1], Equiv.swap 0 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
      · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero]
        have : M 0 1 * M 1 0 - M 0 0 * M 1 1 = -(M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
        rw [this]
        exact hdet.neg.mul c⁻¹.isUnit
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
      · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero]
        rw [← hc]; exact c.isUnit
      · rw [swapMat]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination (-(M 0 0)) * hci
        · linear_combination (-(M 0 1)) * hci
