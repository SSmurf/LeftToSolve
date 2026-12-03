import OMAStatements.S_mo_172071

theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  unfold OMA.S_mo_172071.P OMA.S_mo_172071.Q
  refine ⟨by simp, by simp, by simpa using Polynomial.monic_X_sub_C (1 : ℚ), by norm_num,
    by simp, ?_⟩
  rw [Polynomial.discr_of_degree_eq_two (by compute_degree!)]
  simp [Polynomial.coeff_X]
