import OMAStatements.S_mo_394893

theorem OMA.solution : type_of% @OMA.S_mo_394893.main := by
  refine ⟨![![1, 1], ![0, 3], ![3, 0]], 0, ![1, 2], ?_, ?_, ?_, ?_, ?_⟩
  · intro θ x
    fin_cases θ <;> fin_cases x <;> norm_num
  · intro θ hθ
    fin_cases θ <;> simp_all [Fin.sum_univ_two] <;> norm_num
  · intro x θ hθ
    fin_cases x <;> fin_cases θ <;> simp_all <;> norm_num
  · intro x
    fin_cases x <;> decide
  · simp [Fin.sum_univ_two]
