import OMAStatements.S_mo_260169

theorem OMA.solution : type_of% @OMA.S_mo_260169.main := by
  simp only [OMA.S_mo_260169.f, OMA.S_mo_260169.g, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons]
  norm_num [min_def, max_def]
