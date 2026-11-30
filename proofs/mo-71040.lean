import OMAStatements.S_mo_71040

theorem OMA.solution : type_of% @OMA.S_mo_71040.main := by
  intro X Y _ _ _ _ _ _ f φ
  ext x
  simp [ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.toDual_symm_apply]
