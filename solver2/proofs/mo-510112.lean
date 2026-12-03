import OMAStatements.S_mo_510112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510112.main := by
  intro K V _ _ _ _ A x observe h i
  have hch : Polynomial.aeval A A.charpoly = 0 := LinearMap.aeval_self_charpoly A
  have hdeg : A.charpoly.natDegree = Module.finrank K V := LinearMap.charpoly_natDegree A
  have hmonic : A.charpoly.Monic := LinearMap.charpoly_monic A
  have hmod : Polynomial.aeval A (Polynomial.X ^ i %ₘ A.charpoly) = A ^ i := by
    have h1 := Polynomial.modByMonic_add_div (Polynomial.X ^ i : Polynomial K) A.charpoly
    have h2 := congrArg (Polynomial.aeval A) h1
    simpa [hch] using h2
  rw [← hmod, Polynomial.aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < Module.finrank K V
  · rw [h j hj, smul_zero]
  · rw [Polynomial.coeff_eq_zero_of_degree_lt, zero_smul]
    calc (Polynomial.X ^ i %ₘ A.charpoly).degree < A.charpoly.degree :=
          Polynomial.degree_modByMonic_lt _ hmonic
      _ = (Module.finrank K V : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
      _ ≤ (j : WithBot ℕ) := by exact_mod_cast not_lt.mp hj
