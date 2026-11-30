import OMAStatements.S_arxiv_2010_08343

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A
  dsimp only
  refine ⟨fun y => ⟨Sum.elim 0 y, ?_⟩, fun c => ⟨fun hc => ⟨c ∘ Sum.inl, ?_⟩, ?_⟩⟩
  · rw [fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]
  · rw [fromCols_mulVec, neg_mulVec, one_mulVec, mulVec_transpose] at hc
    rw [vecMul_fromCols, vecMul_one, neg_add_eq_zero.1 hc, Sum.elim_comp_inl_inr]
  · rintro ⟨x, rfl⟩
    rw [vecMul_fromCols, vecMul_one, fromCols_mulVec_sumElim, neg_mulVec, one_mulVec,
      mulVec_transpose, neg_add_cancel]
