import OMAStatements.S_mo_460956

theorem OMA.solution : type_of% @OMA.S_mo_460956.main :=
  fun _ _ refl cut Γ Δ α h hsub => cut Γ Δ α h (fun β hβ => refl Δ β (hsub hβ))
