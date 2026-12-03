import OMAStatements.S_mo_103107

open OMA.S_mo_103107

theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  intro k G _ _ _ T hT h x
  classical
  have hT0 : ∀ g : G, g ≠ 1 → T g = 0 := by
    intro g hg
    have := hT (fun y => if y = 1 then 1 else 0) g
    simp only [hg, if_false, mul_zero, if_true] at this
    simpa using this.symm
  have hTlin : ∀ y : MonoidAlgebra k G, Tlin T y = y.coeff 1 * T 1 := by
    intro y
    unfold Tlin
    rw [Finset.sum_eq_single 1]
    · intro g _ hg
      rw [hT0 g hg, mul_zero]
    · intro h1
      exact absurd (Finset.mem_univ 1) h1
  rw [hTlin, hTlin]
  unfold ad eps
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply, inv_inv, one_mul, inv_mul_cancel, mul_one, smul_eq_mul]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring
