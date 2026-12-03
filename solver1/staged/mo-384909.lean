import OMAStatements.S_mo_384909
import Mathlib

open Matrix Polynomial

open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_384909.main := by
  intro n M hH hM
  have hsp : Mᵀ * J (Fin n) ℂ = J (Fin n) ℂ * -M := by
    rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule] at hM
    exact hM
  have hT : Mᵀ = J (Fin n) ℂ * M * J (Fin n) ℂ := by
    have h1 : Mᵀ * (J (Fin n) ℂ * J (Fin n) ℂ) = J (Fin n) ℂ * -M * J (Fin n) ℂ := by
      rw [← Matrix.mul_assoc, hsp]
    simp only [J_squared, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_inj] at h1
    exact h1
  have hchar : (-M).charpoly = M.charpoly := by
    rw [← Matrix.charpoly_transpose M, hT, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      J_squared, neg_one_mul]
  have hneg : (-M).charpoly = M.charpoly.comp (-X) := by
    have h1 : (compRingHom (-X : ℂ[X])).mapMatrix (charmatrix M) = -charmatrix (-M) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp
        ring
      · simp [h]
    have h2 := RingHom.map_det (compRingHom (-X : ℂ[X])) (charmatrix M)
    rw [h1, Matrix.det_neg, Fintype.card_sum, Fintype.card_fin, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul, coe_compRingHom_apply] at h2
    rw [Matrix.charpoly, ← h2, Matrix.charpoly]
  have himag : ∀ μ ∈ M.charpoly.roots, μ.re = 0 := by
    intro μ hμ
    rw [mem_roots (Matrix.charpoly_monic M).ne_zero, IsRoot.def, Matrix.eval_charpoly] at hμ
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
    have hMv : M *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv
      rw [← hv]
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    have hr : star v ⬝ᵥ v ≠ 0 := fun h => hv0 (dotProduct_star_self_eq_zero.mp h)
    have h1 : star v ᵥ* Mᴴ = star μ • star v := by
      rw [← Matrix.star_mulVec, hMv, star_smul]
    have h2 : (star v ᵥ* Mᴴ) ⬝ᵥ v = -(μ * (star v ⬝ᵥ v)) := by
      rw [hH, Matrix.vecMul_neg, neg_dotProduct, ← Matrix.dotProduct_mulVec, hMv,
        dotProduct_smul, smul_eq_mul]
    rw [h1, smul_dotProduct, smul_eq_mul] at h2
    have h3 : (star μ + μ) * (star v ⬝ᵥ v) = 0 := by linear_combination h2
    have h4 : star μ + μ = 0 := (mul_eq_zero.mp h3).resolve_right hr
    have h5 := congrArg Complex.re h4
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at h5
    linarith
  have key : ∀ (k : ℕ) (s : Multiset ℂ), Multiset.card s ≤ k → s.map (fun x => -x) = s →
      (∀ μ ∈ s, μ.re = 0) → 0 ≤ s.prod := by
    intro k
    induction k with
    | zero =>
      intro s hs _ _
      rw [Multiset.card_eq_zero.mp (Nat.le_zero.mp hs)]
      simp
    | succ k ih =>
      intro s hs hsym hre
      rcases Multiset.empty_or_exists_mem s with h | ⟨a, ha⟩
      · rw [h]
        simp
      by_cases ha0 : a = 0
      · rw [Multiset.prod_eq_zero (ha0 ▸ ha)]
      have hna : -a ∈ s := by
        have h1 : a ∈ s.map (fun x => -x) := hsym.symm ▸ ha
        obtain ⟨b, hb, hba⟩ := Multiset.mem_map.mp h1
        rw [← hba, neg_neg]
        exact hb
      have hne : -a ≠ a := by
        intro h
        apply ha0
        linear_combination -h / 2
      have hna' : -a ∈ s.erase a := (Multiset.mem_erase_of_ne hne).mpr hna
      obtain ⟨t, hs'⟩ : ∃ t, s = a ::ₘ (-a) ::ₘ t :=
        ⟨(s.erase a).erase (-a), by rw [Multiset.cons_erase hna', Multiset.cons_erase ha]⟩
      subst hs'
      have htsym : t.map (fun x => -x) = t := by
        have h1 := hsym
        rw [Multiset.map_cons, Multiset.map_cons, neg_neg, Multiset.cons_swap (-a) a] at h1
        exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h1)
      have htre : ∀ μ ∈ t, μ.re = 0 := fun μ hμ =>
        hre μ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hμ))
      have htcard : Multiset.card t ≤ k := by
        simp only [Multiset.card_cons] at hs
        omega
      have hpos : (0 : ℂ) ≤ a * -a := by
        have hre0 : a.re = 0 := hre a (Multiset.mem_cons_self a _)
        rw [Complex.le_def]
        constructor
        · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.zero_re, hre0]
          nlinarith [mul_self_nonneg a.im]
        · simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.zero_im, hre0]
          ring
      rw [Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc]
      exact mul_nonneg hpos (ih t htcard htsym htre)
  have hsymm : M.charpoly.roots.map (fun x => -x) = M.charpoly.roots := by
    rw [← roots_comp_neg_X, ← hneg, hchar]
  have h0 := key _ _ le_rfl hsymm himag
  rw [← Matrix.det_eq_prod_roots_charpoly, Complex.le_def] at h0
  exact ⟨by simpa using h0.1, by simpa using h0.2.symm⟩
