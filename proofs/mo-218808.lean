import OMAStatements.S_mo_218808

open OMA.S_mo_218808

theorem OMA.solution : type_of% @OMA.S_mo_218808.main := by
  intro G _ H V _ _ hext
  refine ⟨{
    toFun := fun x => Quotient.lift (s := assocSetoid G H V)
      (fun p : G × V => ((Quotient.mk (rightCosetSetoid G H) p.1 : RightCoset G H), p.1 • p.2))
      (by
        rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨h, h1, h2⟩
        dsimp only at h1 h2 ⊢
        subst h1 h2
        refine Prod.ext (Quotient.sound ⟨h, rfl⟩) ?_
        dsimp only
        rw [← hext, Subgroup.coe_inv, mul_smul, smul_inv_smul]) x
    invFun := fun y => Quotient.lift (s := rightCosetSetoid G H)
      (fun g : G => (Quotient.mk (assocSetoid G H V) (g, g⁻¹ • y.2) : AssociatedBundle G H V))
      (by
        rintro a b ⟨h, rfl⟩
        apply Quotient.sound
        refine ⟨h, rfl, ?_⟩
        dsimp only
        rw [← hext, Subgroup.coe_inv, mul_inv_rev, mul_smul]) y.1
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro x
    induction x using Quotient.ind with
    | _ p =>
      obtain ⟨g, v⟩ := p
      show Quotient.mk _ (g, g⁻¹ • g • v) = Quotient.mk _ (g, v)
      rw [inv_smul_smul]
  · rintro ⟨q, w⟩
    induction q using Quotient.ind with
    | _ g =>
      show ((Quotient.mk _ g : RightCoset G H), g • g⁻¹ • w) = (Quotient.mk _ g, w)
      rw [smul_inv_smul]
