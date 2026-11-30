import OMAStatements.S_mo_89658

theorem OMA.solution : type_of% @OMA.S_mo_89658.main := by
  intro m n A j
  simp [funext_iff, Matrix.mulVec_single]
