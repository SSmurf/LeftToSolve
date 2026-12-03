import OMAStatements.S_mo_507561

/-- The three equal sums of the form `a ^ 8 + b ^ 8 + c ^ 4`, and the second pair,
are checked by direct computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_507561.main := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num
