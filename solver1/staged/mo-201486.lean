import OMAStatements.S_mo_201486

theorem OMA.solution : type_of% @OMA.S_mo_201486.main := by
  refine ⟨fun x y h => ?_, ⟨Real.sqrt (1 / 2), Real.sqrt (1 / 2), ?_, ?_⟩⟩
  · rcases le_total (x ^ 2) (y ^ 2) with hxy | hxy
    · rw [min_eq_left hxy]
      linarith
    · rw [min_eq_right hxy]
      linarith
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num), min_self]
