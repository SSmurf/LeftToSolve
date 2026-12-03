import OMAStatements.S_mo_266031

/-- The game census for the complete graph on five vertices is a finite computation,
checked here by the kernel. -/
theorem OMA.solution : type_of% @OMA.S_mo_266031.main := by
  decide +kernel
