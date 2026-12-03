import OMAStatements.S_mo_315141

open OMA.S_mo_315141

theorem OMA.solution : type_of% @OMA.S_mo_315141.main := by
  have hnorm : ∀ t y : ℕ, ‖e t y‖ = if y = t then 1 else 0 := by
    intro t y
    by_cases h : y = t
    · subst h; simp [e]
    · simp [e, h, Ne.symm h]
  have hnot : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
    rw [summable_const_iff]; exact one_ne_zero
  refine ⟨⟨1, fun t => ?_⟩, ⟨1, fun y => ?_⟩, ?_, ?_⟩
  · simp_rw [hnorm t]; simp
  · have : ∀ t, ‖e t y‖ = if t = y then 1 else 0 := by
      intro t; rw [hnorm]; by_cases h : y = t <;> simp [h, eq_comm]
    simp_rw [this]; simp
  · intro p q hp hq hs
    have hq0 : q ≠ 0 := (by linarith : (0:ℝ) < q).ne'
    have hin : ∀ t, (∑' y : ℕ, Real.rpow ‖e t y‖ q) = 1 := by
      intro t
      have : ∀ y, Real.rpow ‖e t y‖ q = if y = t then 1 else 0 := by
        intro y; rw [hnorm]; split_ifs
        · exact Real.one_rpow q
        · exact Real.zero_rpow hq0
      simp_rw [this]; simp
    have : (fun t : ℕ => Real.rpow (∑' y : ℕ, Real.rpow ‖e t y‖ q) (p / q)) = fun _ => 1 := by
      funext t; rw [hin t]; exact Real.one_rpow _
    unfold MemLpLqFinite at hs
    rw [this] at hs; exact hnot hs
  · intro p hp hs
    have hsup : ∀ t : ℕ, sSup (Set.range (fun y : ℕ => ‖e t y‖)) = 1 := by
      intro t
      apply IsGreatest.csSup_eq
      refine ⟨⟨t, by show ‖e t t‖ = 1; rw [hnorm]; simp⟩, ?_⟩
      rintro _ ⟨y, rfl⟩
      show ‖e t y‖ ≤ 1
      rw [hnorm]; split_ifs <;> norm_num
    have : (fun t : ℕ => Real.rpow (sSup (Set.range (fun y : ℕ => ‖e t y‖))) p) = fun _ => 1 := by
      funext t; rw [hsup t]; exact Real.one_rpow _
    unfold MemLpLInf at hs
    rw [this] at hs; exact hnot hs
