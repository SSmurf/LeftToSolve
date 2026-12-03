import OMAStatements.S_mo_365706

open OMA.S_mo_365706

theorem OMA.solution : type_of% @OMA.S_mo_365706.main := by
  refine ⟨fun _ => 0, ?_⟩
  intro n E hE _
  obtain ⟨⟨_, _, z⟩, _⟩ := hE
  exact z.elim0
