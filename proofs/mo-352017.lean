import OMAStatements.S_mo_352017

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352017.main) := by
  intro h
  have key := h 2
    (fun i j k => ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
      ![![0, 1, 0], ![0, 0, 1], ![1, 1, 0]],
      ![![0, 0, 1], ![1, 1, 0], ![0, 1, 1]]] i j k) ![0, 2, 1]
    (by unfold OMA.S_mo_352017.Neutral; decide)
    (by unfold OMA.S_mo_352017.Assoc; decide)
    (by unfold OMA.S_mo_352017.Invertible; decide) 1 1 1
  revert key
  decide
