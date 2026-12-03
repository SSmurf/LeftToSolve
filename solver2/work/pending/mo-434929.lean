import OMAStatements.S_mo_434929
import Mathlib

namespace OMA.Aux434929

lemma sparse {n : ℕ} (a b : ℕ) (w : Fin n → ℝ) (hw : ∀ j, w j ≠ 0 → a ≤ j.val ∧ j.val < b) :
    (Function.support w).ncard ≤ b - a := by
  classical
  calc (Function.support w).ncard
      ≤ ((Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < b) : Finset (Fin n)) :
          Set (Fin n)).ncard := by
        apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
        intro j hj
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hw j hj⟩
    _ = (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < b)).card :=
        Set.ncard_coe_finset _
    _ ≤ (Finset.Ico a b).card := by
        apply Finset.card_le_card_of_injOn (fun j : Fin n => j.val)
        · intro j hj
          have hj' := Finset.mem_filter.mp hj
          exact Finset.mem_Ico.mpr hj'.2
        · intro i _ j _ h
          exact Fin.val_injective h
    _ = b - a := Nat.card_Ico a b

lemma lower (m n k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (hmn : m < n) (hmk : m < 2 * k) :
    ¬ Set.InjOn M.mulVec {x : Fin n → ℝ | (Function.support x).ncard ≤ k} := by
  intro hinj
  have hnotLI : ¬ LinearIndependent ℝ
      (fun j' : Fin (m+1) => fun i : Fin m => M i (Fin.castLE hmn j')) := by
    intro hLI
    have := hLI.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  obtain ⟨g, hg, j0, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnotLI
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℝ,
    z = fun j => if h : j.val < m + 1 then g ⟨j.val, h⟩ else 0 := ⟨_, rfl⟩
  have hz0 : ∀ j : Fin n, ¬ j.val < m + 1 → z j = 0 := by
    intro j hj
    rw [hz]
    show (if h : j.val < m + 1 then g ⟨j.val, h⟩ else 0) = 0
    rw [dif_neg hj]
  have hzc : ∀ j' : Fin (m+1), z (Fin.castLE hmn j') = g j' := by
    intro j'
    rw [hz]
    show (if h : (Fin.castLE hmn j').val < m + 1 then g ⟨(Fin.castLE hmn j').val, h⟩ else 0) = g j'
    rw [dif_pos (show (Fin.castLE hmn j').val < m + 1 from j'.isLt)]
    rfl
  have hMz : M.mulVec z = 0 := by
    funext i
    show ∑ j, M i j * z j = 0
    have hsub : ∑ j, M i j * z j
        = ∑ j ∈ Finset.univ.map (Fin.castLEEmb hmn), M i j * z j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      rw [hz0 j, mul_zero]
      intro hlt
      apply hj
      rw [Finset.mem_map]
      exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hsub, Finset.sum_map]
    have := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro j' _
    show M i (Fin.castLE hmn j') * z (Fin.castLE hmn j') = g j' * M i (Fin.castLE hmn j')
    rw [hzc, mul_comm]
  have hzne : z ≠ 0 := by
    intro h
    apply hj0
    rw [← hzc j0, h]
    rfl
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, x = fun j => if j.val < k then z j else 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, y = fun j => if j.val < k then 0 else -z j := ⟨_, rfl⟩
  have hxy : x - y = z := by
    funext j
    rw [hx, hy]
    show (if j.val < k then z j else 0) - (if j.val < k then 0 else -z j) = z j
    split_ifs <;> ring
  have hxs : (Function.support x).ncard ≤ k := by
    have := sparse 0 k x (fun j hj => by
      refine ⟨Nat.zero_le _, ?_⟩
      by_contra hlt
      apply hj
      rw [hx]
      show (if j.val < k then z j else 0) = 0
      rw [if_neg hlt])
    simpa using this
  have hys : (Function.support y).ncard ≤ k := by
    have := sparse k (m+1) y (fun j hj => by
      constructor
      · by_contra hlt
        push Not at hlt
        apply hj
        rw [hy]
        show (if j.val < k then (0:ℝ) else -z j) = 0
        rw [if_pos hlt]
      · by_contra hlt
        apply hj
        rw [hy]
        show (if j.val < k then (0:ℝ) else -z j) = 0
        rw [hz0 j hlt]
        simp)
    omega
  have hM : M.mulVec x = M.mulVec y := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, hxy, hMz]
  have := hinj hxs hys hM
  rw [← hxy, this, sub_self] at hzne
  exact hzne rfl

lemma upper (n k : ℕ) : ∃ M : Matrix (Fin (2 * k)) (Fin n) ℝ,
    Set.InjOn M.mulVec {x : Fin n → ℝ | (Function.support x).ncard ≤ k} := by
  classical
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin (2 * k)) (Fin n) ℝ,
    M = fun i j => ((j.val : ℕ) : ℝ) ^ i.val := ⟨_, rfl⟩
  refine ⟨M, ?_⟩
  intro x hx y hy hxy
  have hx' : (Function.support x).ncard ≤ k := hx
  have hy' : (Function.support y).ncard ≤ k := hy
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℝ, z = x - y := ⟨_, rfl⟩
  have h0 : M.mulVec z = 0 := by
    rw [hz, Matrix.mulVec_sub, sub_eq_zero]
    exact hxy
  have hMz : ∀ i : Fin (2 * k), ∑ j : Fin n, ((j.val : ℕ) : ℝ) ^ i.val * z j = 0 := by
    intro i
    have := congrFun h0 i
    rw [hMdef] at this
    exact this
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n), T = Finset.univ.filter (fun j => z j ≠ 0) := ⟨_, rfl⟩
  have hTcard : T.card ≤ 2 * k := by
    have hTs : (T : Set (Fin n)) = Function.support z := by
      ext j
      rw [hT]
      simp
    have h1 : (Function.support z).ncard ≤ (Function.support x ∪ Function.support y).ncard := by
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      rw [hz]
      exact Function.support_sub x y
    have h2 := Set.ncard_union_le (Function.support x) (Function.support y)
    have h3 : T.card = (Function.support z).ncard := by rw [← hTs, Set.ncard_coe_finset]
    omega
  have hz0 : z = 0 := by
    by_contra hne
    obtain ⟨j0, hj0⟩ : ∃ j, z j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hj0T : j0 ∈ T := by rw [hT]; simp [hj0]
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℝ,
      P = ∏ j ∈ T.erase j0, (Polynomial.X - Polynomial.C ((j.val : ℕ) : ℝ)) := ⟨_, rfl⟩
    have hdeg : P.natDegree < 2 * k := by
      rw [hP, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem hj0T]
      have : 0 < T.card := Finset.card_pos.mpr ⟨j0, hj0T⟩
      omega
    have hsum : ∑ j : Fin n, P.eval ((j.val : ℕ) : ℝ) * z j = 0 := by
      have hexp : ∀ j : Fin n, P.eval ((j.val : ℕ) : ℝ) * z j
          = ∑ i : Fin (2 * k), P.coeff i.val * (((j.val : ℕ) : ℝ) ^ i.val * z j) := by
        intro j
        rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_mul, Finset.sum_range]
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.mul_sum, hMz i, mul_zero]
    have hsingle : ∑ j : Fin n, P.eval ((j.val : ℕ) : ℝ) * z j
        = P.eval ((j0.val : ℕ) : ℝ) * z j0 := by
      apply Finset.sum_eq_single j0
      · intro j _ hjne
        by_cases hzj : z j = 0
        · rw [hzj, mul_zero]
        · have hjT : j ∈ T.erase j0 := Finset.mem_erase.mpr ⟨hjne, by rw [hT]; simp [hzj]⟩
          rw [hP, Polynomial.eval_prod, Finset.prod_eq_zero hjT (by simp), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hPne : P.eval ((j0.val : ℕ) : ℝ) ≠ 0 := by
      rw [hP, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro j hj
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      intro h
      have : j0.val = j.val := by exact_mod_cast h
      exact (Finset.ne_of_mem_erase hj) (Fin.ext this.symm)
    rw [hsingle] at hsum
    rcases mul_eq_zero.mp hsum with h | h
    · exact hPne h
    · exact hj0 h
  have : x - y = 0 := by rw [← hz]; exact hz0
  exact sub_eq_zero.mp this

end OMA.Aux434929

open OMA.Aux434929 in
theorem OMA.solution : type_of% @OMA.S_mo_434929.main := by
  intro n k
  show (if 2 * k < n then IsLeast {m | m < n ∧ ∃ M : Matrix (Fin m) (Fin n) ℝ,
      Set.InjOn M.mulVec {x : Fin n → ℝ | (Function.support x).ncard ≤ k}} (2 * k)
    else {m | m < n ∧ ∃ M : Matrix (Fin m) (Fin n) ℝ,
      Set.InjOn M.mulVec {x : Fin n → ℝ | (Function.support x).ncard ≤ k}} = ∅)
  split_ifs with h
  · refine ⟨⟨h, upper n k⟩, ?_⟩
    rintro m ⟨hmn, M, hM⟩
    by_contra hlt
    push Not at hlt
    exact lower m n k M hmn hlt hM
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro m ⟨hmn, M, hM⟩
    exact lower m n k M hmn (by omega) hM
