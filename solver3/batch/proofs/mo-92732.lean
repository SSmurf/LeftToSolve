import OMAStatements.S_mo_92732
import Mathlib

namespace OMA.S_mo_92732.Proof

open OMA.S_mo_92732 Matrix

theorem sq_nonneg_entries (n : ℕ) (a b c : Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α M β : ℝ) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hα : 0 < α) (hβ : 0 < β) (hM : 2 * β * M < α ^ 2)
    (hexc : ∀ i j, exceptional a b i j → A i j = -β)
    (hreg : ∀ i j, ¬ exceptional a b i j → α ≤ A i j ∧ A i j ≤ M) (i j : Fin n) :
    0 ≤ (A * A) i j := by
  classical
  have hM0 : 0 < M := lt_of_lt_of_le hα
    (le_trans (hreg c c (by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> [exact hca h; exact hcb h])).1
      (hreg c c (by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> [exact hca h; exact hcb h])).2)
  have hβM : 0 < β * M := mul_pos hβ hM0
  have hterm : ∀ k : Fin n, (if k = c then α ^ 2 else 0)
      - β * M * (if k = (if i = a then b else a) then 1 else 0)
      - β * M * (if k = (if j = b then a else b) then 1 else 0) ≤ A i k * A k j := by
    intro k
    have p1 : exceptional a b i k → k = (if i = a then b else a) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [if_pos h1]; exact h2
      · rw [if_neg (by rw [h1]; exact hab.symm)]; exact h2
    have p2 : exceptional a b k j → k = (if j = b then a else b) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [if_pos h2]; exact h1
      · rw [if_neg (by rw [h2]; exact hab)]; exact h1
    have q1 : (0 : ℝ) ≤ (if k = (if i = a then b else a) then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have q2 : (0 : ℝ) ≤ (if k = (if j = b then a else b) then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    by_cases e1 : exceptional a b i k
    · have hk1 := p1 e1
      have hkc : k ≠ c := by
        rintro rfl
        rcases e1 with ⟨-, h⟩ | ⟨-, h⟩
        · exact hcb h
        · exact hca h
      rw [if_neg hkc, if_pos hk1, hexc i k e1]
      by_cases e2 : exceptional a b k j
      · rw [if_pos (p2 e2), hexc k j e2]
        nlinarith
      · have := (hreg k j e2).2
        have := mul_le_mul_of_nonneg_left this hβ.le
        nlinarith [mul_nonneg hβM.le q2]
    · obtain ⟨l1, u1⟩ := hreg i k e1
      by_cases e2 : exceptional a b k j
      · have hk2 := p2 e2
        have hkc : k ≠ c := by
          rintro rfl
          rcases e2 with ⟨h, -⟩ | ⟨h, -⟩
          · exact hca h
          · exact hcb h
        rw [if_neg hkc, if_pos hk2, hexc k j e2]
        have := mul_le_mul_of_nonneg_left u1 hβ.le
        nlinarith [mul_nonneg hβM.le q1]
      · obtain ⟨l2, u2⟩ := hreg k j e2
        have hprod : α ^ 2 ≤ A i k * A k j := by
          rw [sq]
          exact mul_le_mul l1 l2 hα.le (le_trans hα.le l1)
        have h1 := mul_nonneg hβM.le q1
        have h2 := mul_nonneg hβM.le q2
        split_ifs <;> nlinarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ c, Finset.sum_ite_eq' Finset.univ, Finset.sum_ite_eq' Finset.univ] at hsum
  simp only [Finset.mem_univ, if_true] at hsum
  rw [Matrix.mul_apply]
  linarith

end OMA.S_mo_92732.Proof

open OMA.S_mo_92732 OMA.S_mo_92732.Proof Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_92732.main := by
  intro n a b c A α M β r hab hca hcb _ hα hβ hr hM hexc hreg hrow
  refine ⟨fun _ => 1, fun _ => one_pos, ?_, ?_⟩
  · funext i
    simp [Matrix.mulVec, dotProduct, hrow]
  · intro μ hμ
    have hB := sq_nonneg_entries n a b c A α M β hab hca hcb hα hβ hM hexc hreg
    have hBrow : ∀ i, ∑ j, (A * A) i j = r ^ 2 := by
      intro i
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hrow]
      rw [← Finset.sum_mul, hrow, sq]
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hμ
    have hAw : A *ᵥ w = μ • w := by
      rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec] at hw
      exact hw.symm
    have hBw : (A * A) *ᵥ w = (μ ^ 2) • w := by
      rw [← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul, hAw, smul_smul, sq]
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => |w i|) ⟨a, Finset.mem_univ a⟩
    have hpos : 0 < |w i0| := by
      rw [abs_pos]
      intro h0
      apply hw0
      funext i
      have := hi0 i (Finset.mem_univ i)
      rw [h0, abs_zero] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    have h1 := congrFun hBw i0
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : μ ^ 2 * |w i0| ≤ r ^ 2 * |w i0| := by
      calc μ ^ 2 * |w i0| = |μ ^ 2 * w i0| := by rw [abs_mul, abs_of_nonneg (sq_nonneg μ)]
        _ = |∑ j, (A * A) i0 j * w j| := by rw [h1]
        _ ≤ ∑ j, |(A * A) i0 j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, (A * A) i0 j * |w i0| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hB i0 j)]
            exact mul_le_mul_of_nonneg_left (hi0 j (Finset.mem_univ j)) (hB i0 j)
        _ = r ^ 2 * |w i0| := by rw [← Finset.sum_mul, hBrow]
    have h3 : μ ^ 2 ≤ r ^ 2 := le_of_mul_le_mul_right h2 hpos
    exact abs_le_of_sq_le_sq h3 hr.le
