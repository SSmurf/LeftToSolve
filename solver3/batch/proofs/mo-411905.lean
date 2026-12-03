import OMAStatements.S_mo_411905
import Mathlib

open OMA.S_mo_411905 in
theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  constructor
  · intro n A _ ⟨w, hw, hdom⟩ μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hne : v ≠ 0 := hv.2
    have heq : (A.map Complex.ofReal).mulVec v = μ • v := by
      have := hv.apply_eq_smul
      simpa [Matrix.toLin'_apply] using this
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖ / w i)
      ⟨j, Finset.mem_univ _⟩
    set t := ‖v i‖ / w i with ht
    have htpos : 0 < t := by
      have h1 : 0 < ‖v j‖ / w j := div_pos (norm_pos_iff.2 hj) (hw j)
      exact lt_of_lt_of_le h1 (hi j (Finset.mem_univ _))
    have hvi : ‖v i‖ = t * w i := by
      rw [ht, div_mul_cancel₀ _ (hw i).ne']
    have hvk : ∀ k, ‖v k‖ ≤ t * w k := by
      intro k
      have := hi k (Finset.mem_univ _)
      rwa [div_le_iff₀ (hw k)] at this
    have hrow : (μ - (A i i : ℂ)) * v i = ∑ k ∈ Finset.univ.erase i, (A i k : ℂ) * v k := by
      have h1 := congrFun heq i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
      linear_combination -h1
    have hbound : ‖μ - (A i i : ℂ)‖ * (t * w i) < A i i * (t * w i) := by
      calc ‖μ - (A i i : ℂ)‖ * (t * w i) = ‖(μ - (A i i : ℂ)) * v i‖ := by
            rw [norm_mul, hvi]
        _ = ‖∑ k ∈ Finset.univ.erase i, (A i k : ℂ) * v k‖ := by rw [hrow]
        _ ≤ ∑ k ∈ Finset.univ.erase i, ‖(A i k : ℂ) * v k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.univ.erase i, |A i k| * w k * t := by
            apply Finset.sum_le_sum
            intro k _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have := mul_le_mul_of_nonneg_left (hvk k) (abs_nonneg (A i k))
            linarith
        _ = (∑ k ∈ Finset.univ.erase i, |A i k| * w k) * t := by rw [Finset.sum_mul]
        _ < A i i * w i * t := mul_lt_mul_of_pos_right (hdom i) htpos
        _ = A i i * (t * w i) := by ring
    have hlt : ‖μ - (A i i : ℂ)‖ < A i i :=
      lt_of_mul_lt_mul_right hbound (mul_pos htpos (hw i)).le
    have hre : |(μ - (A i i : ℂ)).re| ≤ ‖μ - (A i i : ℂ)‖ := Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have := (abs_le.1 hre).1
    linarith
  · refine ⟨!![1, 2; 2, 5], ?_, ?_, ⟨0, ?_⟩, ![11 / 5, 1], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i <;> simp
    · simp [rowRadius, Fin.sum_univ_two]
    · intro i
      fin_cases i <;> simp
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
