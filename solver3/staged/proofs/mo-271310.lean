import OMAStatements.S_mo_271310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271310.main := by
  intro k _ p hp
  refine ⟨p.coeff 0, MvPolynomial.vars_eq_empty_iff_eq_C.1 ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset p.vars
  have h1 : i ∈ (MvPolynomial.rename (Equiv.swap i j) p).vars := by rw [hp i j]; exact hi
  obtain ⟨i', hi', hsw⟩ := MvPolynomial.mem_vars_rename _ _ h1
  have : i' = j := by
    have := congrArg (Equiv.swap i j) hsw
    simpa using this
  exact hj (this ▸ hi')
