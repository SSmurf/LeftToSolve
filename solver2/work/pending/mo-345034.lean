import OMAStatements.S_mo_345034
import Mathlib

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_345034.main := by
  obtain ⟨b, hb⟩ : ∃ b : Basis (Basis.ofVectorSpaceIndex ℚ ℝ) ℚ ℝ, b = Basis.ofVectorSpace ℚ ℝ :=
    ⟨_, rfl⟩
  have hne : Nonempty (Basis.ofVectorSpaceIndex ℚ ℝ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h10 : (1 : ℝ) = 0 := b.repr.injective (by ext i; exact (h.false i).elim)
    exact one_ne_zero h10
  obtain ⟨i⟩ := hne
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ →+ ℚ, φ = (b.coord i).toAddMonoidHom := ⟨_, rfl⟩
  have hsurj : Function.Surjective φ := by
    intro q
    refine ⟨q • b i, ?_⟩
    rw [hφ]
    show b.coord i (q • b i) = q
    rw [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
  have e : ℝ ⧸ φ.ker ≃+ ℚ := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  exact ⟨φ.ker, e.injective.countable, Infinite.of_injective e.symm e.symm.injective⟩
