import OMAStatements.S_mo_259824

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259824.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnil : Group.IsNilpotent (Equiv.Perm (Fin 2)) :=
    IsPGroup.isNilpotent (p := 2) (IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl))
  exact h 2 ⊤ (fun a b => ⟨Equiv.swap a b, Subgroup.mem_top _, Equiv.swap_apply_left a b⟩)
    inferInstance (Equiv.swap 0 1) (Subgroup.mem_top _) ⟨0, 1, by decide, rfl⟩
