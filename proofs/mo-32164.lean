import OMAStatements.S_mo_32164
import Mathlib

namespace OMA.Aux32164
open OMA.S_mo_32164 Matrix

variable {m n : ℕ}

def sig (m n : ℕ) : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

lemma sig_sq (k : Fin m ⊕ Fin n) : sig m n k * sig m n k = 1 := by
  cases k <;> simp [sig]

lemma sig_ne (k : Fin m ⊕ Fin n) : sig m n k ≠ 0 := by
  intro h; have := sig_sq k; rw [h] at this; simp at this

lemma sig_cases (k : Fin m ⊕ Fin n) : sig m n k = 1 ∨ sig m n k = -1 := by
  cases k <;> simp [sig]

lemma J_eq : J m n = diagonal (sig m n) := rfl

lemma Jmul (v : Fin m ⊕ Fin n → ℝ) : J m n *ᵥ v = fun x => sig m n x * v x := by
  ext x; rw [J_eq, mulVec_diagonal]

lemma refl_orth (v : Fin m ⊕ Fin n → ℝ) (c : ℝ) (hc : c * (v ⬝ᵥ (J m n *ᵥ v)) = 2) :
    IsOrth m n (1 - c • vecMulVec v (J m n *ᵥ v)) := by
  unfold IsOrth
  obtain ⟨w, hw⟩ : ∃ w, w = J m n *ᵥ v := ⟨_, rfl⟩
  rw [← hw] at hc ⊢
  have hJt : (J m n)ᵀ = J m n := by rw [J_eq, diagonal_transpose]
  have h1 : J m n * vecMulVec v w = vecMulVec w w := by rw [mul_vecMulVec, ← hw]
  have h2 : vecMulVec w v * J m n = vecMulVec w w := by
    rw [vecMulVec_mul]
    congr 1
    rw [hw, ← mulVec_transpose, hJt]
  have h3 : vecMulVec w w * vecMulVec v w = (v ⬝ᵥ w) • vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_comm]
  rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  have h4 : (1 - c • vecMulVec w v) * J m n * (1 - c • vecMulVec v w)
      = J m n - c • (J m n * vecMulVec v w) - c • (vecMulVec w v * J m n)
        + (c * c) • (vecMulVec w v * J m n * vecMulVec v w) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul, Matrix.mul_assoc]
    abel
  rw [h4, h1, h2, h3, smul_smul]
  have hcoef : c * c * (v ⬝ᵥ w) = 2 * c := by rw [mul_assoc, hc]; ring
  rw [hcoef]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma comm_entry (A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
    (hA : ∀ B, IsOrth m n B → A * B = B * A) (v : Fin m ⊕ Fin n → ℝ) (c : ℝ)
    (hc : c * (v ⬝ᵥ (J m n *ᵥ v)) = 2) (i j : Fin m ⊕ Fin n) :
    (A *ᵥ v) i * (J m n *ᵥ v) j = v i * ((J m n *ᵥ v) ᵥ* A) j := by
  have h := hA _ (refl_orth v c hc)
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sub_right_inj] at h
  have h' := smul_right_injective _ hc0 h
  have h2 := congrFun (congrFun h' i) j
  rwa [mul_vecMulVec, vecMulVec_mul, vecMulVec_apply, vecMulVec_apply] at h2

end OMA.Aux32164

open OMA.S_mo_32164 OMA.Aux32164 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_32164.main := by
  intro m n hmn
  have hne : Nonempty (Fin m ⊕ Fin n) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨Sum.inr ⟨0, by omega⟩⟩
    · exact ⟨Sum.inl ⟨0, hm⟩⟩
  obtain ⟨k0⟩ := hne
  have h1ne : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) ≠ -1 := by
    intro h
    have h2 := congrFun (congrFun h k0) k0
    rw [Matrix.neg_apply, Matrix.one_apply_eq] at h2
    norm_num at h2
  refine ⟨?_, h1ne⟩
  ext A
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hAo, hAc⟩
    have hdiag : ∀ i k, i ≠ k → A i k = 0 := by
      intro i k hik
      have hq : (2 * sig m n k) * ((Pi.single k 1 : Fin m ⊕ Fin n → ℝ) ⬝ᵥ
          (J m n *ᵥ Pi.single k 1)) = 2 := by
        rw [Jmul, single_dotProduct, one_mul, Pi.single_eq_same, mul_one, mul_assoc, sig_sq,
          mul_one]
      have h := comm_entry A hAc (Pi.single k 1) (2 * sig m n k) hq i k
      rw [mulVec_single_one, Jmul, Pi.single_eq_of_ne hik, zero_mul] at h
      simp only [Pi.single_eq_same, mul_one] at h
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h (sig_ne k)
    have hAv : ∀ (v : Fin m ⊕ Fin n → ℝ) i, (A *ᵥ v) i = A i i * v i := by
      intro v i
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [hdiag i l (Ne.symm hl), zero_mul])
        (fun h => absurd (Finset.mem_univ i) h)]
    have hvA : ∀ (v : Fin m ⊕ Fin n → ℝ) j, (v ᵥ* A) j = v j * A j j := by
      intro v j
      simp only [vecMul, dotProduct]
      rw [Finset.sum_eq_single j (fun l _ hl => by rw [hdiag l j hl, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h)]
    have heq : ∀ i j, i ≠ j → A i i = A j j := by
      intro i j hij
      obtain ⟨v, hv⟩ : ∃ v : Fin m ⊕ Fin n → ℝ, v = Pi.single i 1 + Pi.single j 2 := ⟨_, rfl⟩
      have hvi : v i = 1 := by rw [hv]; simp [Pi.single_eq_of_ne hij]
      have hvj : v j = 2 := by rw [hv]; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      have hq0 : v ⬝ᵥ (J m n *ᵥ v) = sig m n i + 4 * sig m n j := by
        rw [Jmul, hv]
        simp only [dotProduct, Pi.add_apply]
        rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij]
        · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
          ring
        · intro l _ hl
          simp [Pi.single_eq_of_ne hl.1, Pi.single_eq_of_ne hl.2]
      have hq1 : sig m n i + 4 * sig m n j ≠ 0 := by
        rcases sig_cases i with h1 | h1 <;> rcases sig_cases j with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      have hq : (2 / (sig m n i + 4 * sig m n j)) * (v ⬝ᵥ (J m n *ᵥ v)) = 2 := by
        rw [hq0]; field_simp
      have h := comm_entry A hAc v _ hq i j
      rw [hAv, hvA, Jmul] at h
      simp only [hvi, hvj] at h
      have hs := sig_ne j
      have h5 : (A i i - A j j) * (2 * sig m n j) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h5 with h6 | h6
      · linarith
      · exact absurd h6 (mul_ne_zero two_ne_zero hs)
    have hA : A = A k0 k0 • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
      ext i j
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, mul_one]
        by_cases hik : i = k0
        · rw [hik]
        · exact heq i k0 hik
      · rw [if_neg hij, mul_zero]; exact hdiag i j hij
    have hsq : A k0 k0 * A k0 k0 = 1 := by
      have h := hAo
      unfold IsOrth at h
      rw [hA] at h
      have h2 := congrFun (congrFun h k0) k0
      simp only [transpose_smul, transpose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
        Matrix.smul_apply, smul_eq_mul, J_eq, diagonal_apply_eq] at h2
      have hs := sig_ne k0
      have h5 : (A k0 k0 * A k0 k0 - 1) * sig m n k0 = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h5 with h6 | h6
      · linarith
      · exact absurd h6 hs
    have hpm : A k0 k0 = 1 ∨ A k0 k0 = -1 := by
      have h5 : (A k0 k0 - 1) * (A k0 k0 + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp h5 with h6 | h6
      · left; linarith
      · right; linarith
    rcases hpm with h | h
    · left; rw [hA, h, one_smul]
    · right; rw [hA, h, neg_smul, one_smul]
  · rintro (rfl | rfl)
    · refine ⟨?_, fun B _ => by rw [one_mul, mul_one]⟩
      unfold IsOrth
      rw [transpose_one, one_mul, mul_one]
    · refine ⟨?_, fun B _ => by rw [neg_mul, mul_neg, one_mul, mul_one]⟩
      unfold IsOrth
      rw [transpose_neg, transpose_one, neg_mul, mul_neg, one_mul, mul_one, neg_neg]
