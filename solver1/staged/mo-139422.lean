import OMAStatements.S_mo_139422

theorem OMA.solution : type_of% @OMA.S_mo_139422.main := by
  intro G R _ _ _ _ u hu
  have key : ∀ g : G, (u g : R) ^ Fintype.card G * (g • ∏ h, (u h : R)) = ∏ h, (u h : R) := by
    intro g
    rw [Finset.smul_prod', ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp_rw [← hu]
    exact Equiv.prod_comp (Equiv.mulLeft g) (fun h => (u h : R))
  refine ⟨LinearEquiv.smulOfUnit (∏ h, u h), fun g r => ?_⟩
  show ((∏ h, u h : Rˣ) : R) * (g • r) = (u g : R) ^ Fintype.card G * (g • (((∏ h, u h : Rˣ) : R) * r))
  rw [Units.coe_prod, smul_mul', ← mul_assoc, key]
