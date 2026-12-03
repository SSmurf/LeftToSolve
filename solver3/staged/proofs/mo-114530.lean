import OMAStatements.S_mo_114530
import Mathlib

open OMA.S_mo_114530 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_114530.main := by
  intro n hn m S heq
  set e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1 with he
  have hsum : ∑ i, |e i| = 1 := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [he]
    · intro b _ hb
      simp [he, hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 : e ∈ S.feasibleX := by rw [heq]; exact hsum
  have h2 : -e ∈ S.feasibleX := by
    rw [heq]
    show ∑ i, |(-e) i| = 1
    simpa using hsum
  obtain ⟨y1, hy1⟩ := h1
  obtain ⟨y2, hy2⟩ := h2
  have h0 : (0 : Fin n → ℝ) ∈ S.feasibleX := by
    refine ⟨(1 / 2 : ℝ) • y1 + (1 / 2 : ℝ) • y2, ?_, ?_⟩
    · intro i
      have a1 := hy1.1 i
      have a2 := hy2.1 i
      simp only [mulVec_add, mulVec_smul, mulVec_neg, mulVec_zero, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at a1 a2 ⊢
      linarith
    · intro j
      have a1 := hy1.2 j
      have a2 := hy2.2 j
      simp only [mulVec_add, mulVec_smul, mulVec_neg, mulVec_zero, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at a1 a2 ⊢
      linarith
  rw [heq] at h0
  have : ∑ i : Fin n, |(0 : Fin n → ℝ) i| = 1 := h0
  simp at this
