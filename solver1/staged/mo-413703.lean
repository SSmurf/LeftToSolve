import OMAStatements.S_mo_413703

namespace P413703

open OMA.S_mo_413703

theorem prod_fun_succ {M : Type*} [CommMonoid M] (n : ℕ) (g : (Fin (n + 1) → Bool) → M) :
    ∏ κ, g κ = ∏ b : Bool, ∏ κ : Fin n → Bool, g (Fin.cons b κ) := by
  rw [← Fintype.prod_prod_type' (fun b κ => g (Fin.cons b κ))]
  exact (Fintype.prod_equiv (Fin.consEquiv fun _ => Bool) _ _ (fun _ => rfl)).symm

theorem Q3_eq (x : Fin 3 → ℝ) : Q x = 2 * ∑ i, x i ^ 4 - (∑ i, x i ^ 2) ^ 2 := by
  simp only [Q, prod_fun_succ, Fintype.prod_unique, Fintype.prod_bool, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ]
  simp
  ring

theorem Q4_eq (x : Fin 4 → ℝ) : Q x = (-5 * (∑ i, x i ^ 2) ^ 4 + 36 * (∑ i, x i ^ 2) ^ 2 * ∑ i, x i ^ 4
    - 12 * (∑ i, x i ^ 4) ^ 2 - 64 * (∑ i, x i ^ 2) * (∑ i, x i ^ 6) + 48 * ∑ i, x i ^ 8) / 3 := by
  simp only [Q, prod_fun_succ, Fintype.prod_unique, Fintype.prod_bool, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ]
  simp
  ring

theorem sum_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (k : ℕ) (hk : Even k) :
    ∑ j, Function.update x i (-x i) j ^ k = ∑ j, x j ^ k := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h
    simp [hk.neg_pow]
  · simp [Function.update_of_ne h]

end P413703

open P413703 in
/-- Both products are explicit symmetric polynomials in the squares `x i ^ 2`
(power sums of the squares), so permutations and sign changes leave them unchanged. -/
theorem OMA.solution : type_of% @OMA.S_mo_413703.main := by
  refine ⟨fun x => ⟨fun σ => ?_, fun i => ?_⟩, fun x => ⟨fun σ => ?_, fun i => ?_⟩⟩
  · rw [Q3_eq, Q3_eq]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => x i ^ 4), Equiv.sum_comp σ (fun i => x i ^ 2)]
  · rw [Q3_eq, Q3_eq, sum_update x i 4 (by decide), sum_update x i 2 (by decide)]
  · rw [Q4_eq, Q4_eq]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => x i ^ 2), Equiv.sum_comp σ (fun i => x i ^ 4),
      Equiv.sum_comp σ (fun i => x i ^ 6), Equiv.sum_comp σ (fun i => x i ^ 8)]
  · rw [Q4_eq, Q4_eq, sum_update x i 2 (by decide), sum_update x i 4 (by decide),
      sum_update x i 6 (by decide), sum_update x i 8 (by decide)]
