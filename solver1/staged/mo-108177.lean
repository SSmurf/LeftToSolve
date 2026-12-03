import OMAStatements.S_mo_108177

theorem OMA.solution : type_of% @OMA.S_mo_108177.main := by
  intro K _ n r s A B left right
  ext y
  constructor
  · intro hy
    obtain ⟨⟨⟨x1, x2⟩, hx⟩, rfl⟩ := LinearMap.mem_range.mp hy
    have hx' : A x1 - B x2 = 0 := by
      have := LinearMap.mem_ker.mp hx
      simpa [left, right] using this
    refine Submodule.mem_inf.mpr ⟨LinearMap.mem_range.mpr ⟨x1, ?_⟩,
      LinearMap.mem_range.mpr ⟨x2, ?_⟩⟩
    · simp [left]
    · simp only [left, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.fst_apply]
      exact (sub_eq_zero.mp hx').symm
  · intro hy
    obtain ⟨hA, hB⟩ := Submodule.mem_inf.mp hy
    obtain ⟨x1, rfl⟩ := LinearMap.mem_range.mp hA
    obtain ⟨x2, hx2⟩ := LinearMap.mem_range.mp hB
    have hk : ((x1, x2) : (Fin r → K) × (Fin s → K)) ∈ LinearMap.ker (left - right) := by
      rw [LinearMap.mem_ker]
      simp [left, right, hx2]
    exact LinearMap.mem_range.mpr ⟨⟨(x1, x2), hk⟩, by simp [left]⟩
