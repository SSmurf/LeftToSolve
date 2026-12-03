import OMAStatements.S_mo_484623

open DirichletCharacter

theorem OMA.solution : type_of% @OMA.S_mo_484623.main := by
  intro M N _ _ hMN χ
  have hfac : ∀ s : ℂ, 0 < s.re → ∀ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 := by
    intro s hs p hp h
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : χ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h).symm
    have hn : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpp.pos]
      have hχ : ‖χ p‖ ≤ 1 := χ.norm_le_one _
      have hlt : (p : ℝ) ^ (-s).re < 1 := by
        apply Real.rpow_lt_one_of_one_lt_of_neg
        · exact_mod_cast hpp.one_lt
        · rw [Complex.neg_re]; linarith
      calc ‖χ p‖ * (p : ℝ) ^ (-s).re ≤ 1 * (p : ℝ) ^ (-s).re := by gcongr
        _ < 1 := by rw [one_mul]; exact hlt
    rw [h1, norm_one] at hn
    exact lt_irrefl _ hn
  ext s
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1, hz⟩
    refine ⟨h0, h1, ?_⟩
    have hs : s ≠ 1 := by rintro rfl; simp at h1
    rw [LFunction_changeLevel hMN χ (Or.inr hs)] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact h
    · exfalso
      obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.1 h
      exact hfac s h0 p hp hp0
  · rintro ⟨h0, h1, hz⟩
    refine ⟨h0, h1, ?_⟩
    have hs : s ≠ 1 := by rintro rfl; simp at h1
    rw [LFunction_changeLevel hMN χ (Or.inr hs), hz, zero_mul]
