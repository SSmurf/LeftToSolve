import OMAStatements.S_mo_233844

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_233844.main := by
  unfold OMA.S_mo_233844.independentPair OMA.S_mo_233844.vector
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
