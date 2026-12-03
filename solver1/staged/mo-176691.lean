import OMAStatements.S_mo_176691

theorem OMA.solution : type_of% @OMA.S_mo_176691.main := by
  refine ⟨fun s => (hasDerivAt_id' s).const_sub 1, fun s hs => ?_⟩
  have h : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  rw [mul_zero, sub_zero, eq_div_iff h]
  ring
