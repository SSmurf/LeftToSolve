import OMAStatements.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  refine ⟨fun c r hr h => ?_, fun r hr => ⟨0, 1, by simpa using hr, by simpa using hr⟩⟩
  obtain ⟨a1, a2⟩ := abs_lt.mp h.1
  obtain ⟨b1, b2⟩ := abs_lt.mp h.2
  linarith
