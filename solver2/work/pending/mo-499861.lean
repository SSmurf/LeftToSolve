import OMAStatements.S_mo_499861
import Mathlib

namespace OMA.Aux499861

open Matrix

abbrev M (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

def e (n : ℕ) (j k : Fin (n + 1)) : M n := Matrix.single j k 1 - Matrix.single k j 1

theorem bracket (n : ℕ) (j k : Fin (n + 1)) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) :
    e n 0 j * e n 0 k - e n 0 k * e n 0 j = -e n j k := by
  unfold e
  simp [sub_mul, mul_sub, Matrix.single_mul_single_of_ne, hj, hk, hjk, hjk.symm, hj.symm,
    hk.symm]
  abel

theorem all_mem (n : ℕ) (L : Submodule ℝ (M n))
    (hlie : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (gen : ∀ k : Fin (n + 1), k ≠ 0 → e n 0 k ∈ L)
    (A : M n) (hA : Aᵀ = -A) : A ∈ L := by
  have all : ∀ j k, e n j k ∈ L := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      have : e n j j = 0 := by simp [e]
      rw [this]; exact L.zero_mem
    by_cases hj : j = 0
    · subst hj; exact gen k (Ne.symm hjk)
    by_cases hk : k = 0
    · subst hk
      have : e n j 0 = -e n 0 j := by simp [e]
      rw [this]; exact L.neg_mem (gen j hj)
    · have h2 : e n j k = -(e n 0 j * e n 0 k - e n 0 k * e n 0 j) := by
        rw [bracket n j k hj hk hjk, neg_neg]
      rw [h2]; exact L.neg_mem (hlie _ (gen j hj) _ (gen k hk))
  have h1 := Matrix.matrix_eq_sum_single A
  have h2 : Aᵀ = ∑ i, ∑ j, Matrix.single j i (A i j) := by
    conv_lhs => rw [h1]
    simp [Matrix.transpose_sum, Matrix.transpose_single]
  have h3 : ∑ i, ∑ j, A i j • e n i j = A - Aᵀ := by
    simp only [e, smul_sub, Matrix.smul_single, smul_eq_mul, mul_one, Finset.sum_sub_distrib]
    rw [← h1, ← h2]
  have hdecomp : A = (1 / 2 : ℝ) • ∑ i, ∑ j, A i j • e n i j := by
    rw [h3, hA, sub_neg_eq_add, ← two_smul ℝ A, smul_smul]
    norm_num
  rw [hdecomp]
  exact L.smul_mem _ (L.sum_mem fun i _ => L.sum_mem fun j _ => L.smul_mem _ (all i j))

end OMA.Aux499861

open OMA.Aux499861 in
theorem OMA.solution : type_of% @OMA.S_mo_499861.main := by
  intro n
  letI : LieRing (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := LieAlgebra.ofAssociativeAlgebra
  apply le_antisymm
  · rw [LieSubalgebra.lieSpan_le]
    rintro X ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, LieAlgebra.Orthogonal.mem_so]
    rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]
    abel
  · intro A hA
    rw [LieAlgebra.Orthogonal.mem_so] at hA
    rw [← LieSubalgebra.mem_toSubmodule]
    refine all_mem n _ ?_ ?_ A hA
    · intro x hx y hy
      rw [LieSubalgebra.mem_toSubmodule] at hx hy ⊢
      exact LieSubalgebra.lie_mem _ hx hy
    · intro k hk
      rw [LieSubalgebra.mem_toSubmodule]
      exact LieSubalgebra.subset_lieSpan ⟨k, hk, rfl⟩
