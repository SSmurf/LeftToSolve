import OMAStatements.S_mo_124923

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have h0 : OMA.S_mo_124923.e0 (x * (0 : ℝ) ^ 0) = (1 - x)⁻¹ := by
    simp only [pow_zero, mul_one, OMA.S_mo_124923.e0]
    exact tsum_geometric_of_abs_lt_one hx
  rw [← h0]
  refine hasProd_single 0 (fun b hb => ?_)
  simp only [OMA.S_mo_124923.e0]
  rw [zero_pow hb, mul_zero]
  simpa using tsum_geometric_of_abs_lt_one (r := (0 : ℝ)) (by norm_num)
