import OMAStatements.S_mo_141970
import Mathlib

namespace OMA.Aux141970

open Matrix

theorem nonneg_of_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm)
    (hz : OMA.S_mo_141970.IsZMatrix A) (h1 : (fun _ => (1 : ℝ)) ᵥ* A = (fun _ => 1))
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ (A *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  intro k
  by_contra hk
  push_neg at hk
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ x ⟨k, Finset.mem_univ k⟩
  have hxi : x i < 0 := lt_of_le_of_lt (hi k (Finset.mem_univ k)) hk
  have hrow : ∑ j, A i j = 1 := by
    have := congrFun h1 i
    simp only [Matrix.vecMul, dotProduct, one_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl (fun j _ => by
      have := congrFun (congrFun hs i) j
      simpa [Matrix.transpose_apply] using this.symm)
  have hle : (A *ᵥ x) i ≤ ∑ j, A i j * x i := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst hij; exact le_refl _
    · exact mul_le_mul_of_nonpos_left (hi j (Finset.mem_univ j)) (hz i j hij)
  rw [← Finset.sum_mul, hrow, one_mul] at hle
  linarith [hx i]

end OMA.Aux141970

open OMA.Aux141970 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_141970.main := by
  intro n A hs hz h1
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv
    have p1 := nonneg_of_mulVec A hs hz h1 v (fun i => by rw [hAv]; simp)
    have p2 := nonneg_of_mulVec A hs hz h1 (-v) (fun i => by rw [Matrix.mulVec_neg, hAv]; simp)
    funext i
    have := p2 i
    simp only [Pi.neg_apply] at this
    show v i = 0
    exact le_antisymm (by linarith) (p1 i)
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hdet)
  refine ⟨hz, hu, ?_⟩
  intro i j
  have hud : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have key := nonneg_of_mulVec A hs hz h1 (A⁻¹ *ᵥ Pi.single j 1) (fun i => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hud, Matrix.one_mulVec]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_apply, hij]) i
  rw [Matrix.mulVec_single_one] at key
  exact key
