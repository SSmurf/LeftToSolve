import OMAStatements.S_mo_405409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405409.main := by
  intro n A hA
  constructor
  · intro hodd hperm
    have h2 : (2 : ℤ) ∣ A.det - A.permanent := by
      rw [Matrix.det_apply, Matrix.permanent, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp only [h, one_smul, sub_self, dvd_zero]
      · simp only [h, Units.neg_smul, one_smul]
        exact ⟨-∏ i, A (σ i) i, by ring⟩
    rw [hperm, sub_zero] at h2
    exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
  · intro habs
    rw [Matrix.permanent] at habs ⊢
    have hnn : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        0 ≤ ∏ i, (Matrix.of fun i j => |A i j|) (σ i) i :=
      fun σ _ => Finset.prod_nonneg fun i _ => abs_nonneg _
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at habs
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have h0 := habs σ hσ
    rw [Finset.prod_eq_zero_iff] at h0 ⊢
    obtain ⟨i, hi, h0⟩ := h0
    exact ⟨i, hi, abs_eq_zero.mp h0⟩
