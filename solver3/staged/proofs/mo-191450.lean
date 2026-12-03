import OMAStatements.S_mo_191450
import Mathlib

namespace OMA.S_mo_191450.Proof

open OMA.S_mo_191450 Polynomial

noncomputable def L (n d : ℕ) (ω η : Fin n → ℂ) : degreeLT ℂ (d + 1) →ₗ[ℂ] (Fin n → ℂ) where
  toFun p := fun i => (derivative p.1).eval (ω i) - η i * p.1.eval (ω i)
  map_add' p q := by
    ext i
    simp
    ring
  map_smul' c p := by
    ext i
    simp
    ring

theorem Z_eq (n d : ℕ) (ω η : Fin n → ℂ) :
    Z n d ω η = (LinearMap.ker (L n d ω η)).map (degreeLT ℂ (d + 1)).subtype := by
  ext p
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
  change (p.natDegree ≤ d ∧ ∀ i, (derivative p).eval (ω i) = η i * p.eval (ω i)) ↔ _
  constructor
  · rintro ⟨hdeg, h⟩
    refine ⟨⟨p, mem_degreeLT.2 ?_⟩, ?_, rfl⟩
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
    · ext i
      simp [L, h i]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · by_cases h0 : q.1 = 0
      · simp [h0]
      · have := (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 q.2)
        omega
    · have h2 := congrFun hq i
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h2
      exact sub_eq_zero.1 h2

noncomputable def f {n : ℕ} (ω : Fin n → ℂ) (i j : Fin n) : ℂ[X] :=
  C ((ω i - ω j)⁻¹) * (X - C (ω j))

noncomputable def q {n : ℕ} (ω : Fin n → ℂ) (i : Fin n) : ℂ[X] :=
  (X - C (ω i)) * ∏ j ∈ Finset.univ.erase i, (f ω i j) ^ 2

theorem f_eval {n : ℕ} (ω : Fin n → ℂ) (i j : Fin n) : (f ω i j).eval (ω j) = 0 := by
  simp [f]

theorem f_eval_self {n : ℕ} (ω : Fin n → ℂ) (hω : Function.Injective ω) (i j : Fin n)
    (hij : j ≠ i) : (f ω i j).eval (ω i) = 1 := by
  have h : ω i - ω j ≠ 0 := sub_ne_zero.2 (fun h => hij (hω h).symm)
  simp [f, inv_mul_cancel₀ h]

theorem prod_eval_zero {n : ℕ} (ω : Fin n → ℂ) (i k : Fin n) (hki : k ≠ i) :
    (∏ j ∈ Finset.univ.erase i, (f ω i j) ^ 2).eval (ω k) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩) (by simp [f_eval])

theorem q_eval {n : ℕ} (ω : Fin n → ℂ) (i k : Fin n) : (q ω i).eval (ω k) = 0 := by
  by_cases hki : k = i
  · subst hki
    simp [q]
  · rw [q, eval_mul, prod_eval_zero ω i k hki, mul_zero]

theorem q_deriv_self {n : ℕ} (ω : Fin n → ℂ) (hω : Function.Injective ω) (i : Fin n) :
    (derivative (q ω i)).eval (ω i) = 1 := by
  rw [q, derivative_mul, eval_add, eval_mul, eval_mul, eval_prod]
  have h1 : ∏ j ∈ Finset.univ.erase i, eval (ω i) ((f ω i j) ^ 2) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    rw [eval_pow, f_eval_self ω hω i j (Finset.mem_erase.1 hj).1, one_pow]
  rw [h1]
  simp

theorem q_deriv_ne {n : ℕ} (ω : Fin n → ℂ) (i k : Fin n) (hki : k ≠ i) :
    (derivative (q ω i)).eval (ω k) = 0 := by
  rw [q, derivative_mul, eval_add, eval_mul, eval_mul, prod_eval_zero ω i k hki, mul_zero,
    zero_add, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩),
    derivative_mul, eval_add, eval_mul, eval_mul, derivative_pow]
  simp [f_eval]

theorem q_natDegree {n : ℕ} (ω : Fin n → ℂ) (i : Fin n) : (q ω i).natDegree ≤ 2 * n - 1 := by
  have h1 : (X - C (ω i)).natDegree ≤ 1 := natDegree_X_sub_C_le _
  have h2 : (∏ j ∈ Finset.univ.erase i, (f ω i j) ^ 2).natDegree ≤ 2 * (n - 1) := by
    refine le_trans (natDegree_prod_le _ _) ?_
    have h3 : ∀ j ∈ Finset.univ.erase i, ((f ω i j) ^ 2).natDegree ≤ 2 := by
      intro j _
      refine le_trans natDegree_pow_le ?_
      have h4 : (f ω i j).natDegree ≤ 1 :=
        le_trans (natDegree_C_mul_le _ _) (natDegree_X_sub_C_le _)
      omega
    refine le_trans (Finset.sum_le_card_nsmul _ _ 2 h3) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp [mul_comm]
  have h5 := natDegree_mul_le (p := X - C (ω i)) (q := ∏ j ∈ Finset.univ.erase i, (f ω i j) ^ 2)
  have hn : 0 < n := Fin.pos i
  unfold q
  omega

theorem L_surj (n d : ℕ) (ω η : Fin n → ℂ) (hω : Function.Injective ω) (hd : 2 * n - 1 ≤ d) :
    Function.Surjective (L n d ω η) := by
  intro c
  have hdeg : (∑ i, C (c i) * q ω i).natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact le_trans (natDegree_C_mul_le _ _) (le_trans (q_natDegree ω i) hd)
  refine ⟨⟨∑ i, C (c i) * q ω i, mem_degreeLT.2
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg))⟩, ?_⟩
  ext k
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
  rw [derivative_sum, eval_finsetSum, eval_finsetSum]
  have h1 : ∑ i, eval (ω k) (C (c i) * q ω i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [eval_mul, q_eval, mul_zero]
  have h2 : ∑ i, eval (ω k) (derivative (C (c i) * q ω i)) = c k := by
    rw [Finset.sum_eq_single k]
    · rw [derivative_C_mul, eval_mul, eval_C, q_deriv_self ω hω k, mul_one]
    · intro i _ hik
      rw [derivative_C_mul, eval_mul, q_deriv_ne ω i k (Ne.symm hik), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [h1, h2]
  simp

end OMA.S_mo_191450.Proof

open OMA.S_mo_191450 OMA.S_mo_191450.Proof Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_191450.main := by
  intro n d ω η hω hd
  rw [Z_eq, Submodule.finrank_map_subtype_eq]
  have h1 := LinearMap.finrank_range_add_finrank_ker (L n d ω η)
  have h2 : Module.finrank ℂ (degreeLT ℂ (d + 1)) = d + 1 := by
    rw [LinearEquiv.finrank_eq (degreeLTEquiv ℂ (d + 1)), Module.finrank_fin_fun]
  have h3 : Module.finrank ℂ (LinearMap.range (L n d ω η)) = n := by
    rw [LinearMap.range_eq_top.2 (L_surj n d ω η hω hd), finrank_top, Module.finrank_fin_fun]
  omega
