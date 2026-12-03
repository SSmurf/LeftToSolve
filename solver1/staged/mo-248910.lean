import OMAStatements.S_mo_248910

theorem OMA.solution : type_of% @OMA.S_mo_248910.main := by
  intro a b r s C δ hC hδ hars hr hev
  refine ⟨4 * (1 + C), min δ (1 / (4 * (1 + C) ^ 2)), by positivity,
    lt_min hδ (by positivity), ?_⟩
  intro η hη hηε
  have hηδ : η < δ := lt_of_lt_of_le hηε (min_le_left _ _)
  have hηc : η < 1 / (4 * (1 + C) ^ 2) := lt_of_lt_of_le hηε (min_le_right _ _)
  have hr' : ∀ᶠ N in Filter.atTop, |r η N| < η := by
    have := (hr η hη).eventually (Metric.ball_mem_nhds 0 hη)
    filter_upwards [this] with N hN
    simpa [Real.dist_eq] using hN
  filter_upwards [hev η hη hηδ, hr'] with N hN h3
  obtain ⟨h1, h2⟩ := hN
  have hq0 : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hqq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  have hC1 : 0 < 1 + C := by linarith
  have h4 : η * (4 * (1 + C) ^ 2) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hηc
  have hx : (2 * (1 + C) * Real.sqrt η) ^ 2 < 1 := by
    have e : (2 * (1 + C) * Real.sqrt η) ^ 2 = η * (4 * (1 + C) ^ 2) := by
      linear_combination (4 * (1 + C) ^ 2) * hqq
    rw [e]; exact h4
  have hsmall : 2 * (1 + C) * Real.sqrt η < 1 := by
    nlinarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hC1) hq0]
  have habs : |a η N| ≤ (1 + C) * Real.sqrt η ^ 2 := by
    rw [hars, hqq]
    calc |r η N + s η N| ≤ |r η N| + |s η N| := abs_add_le _ _
      _ ≤ (1 + C) * η := by linarith
  have hkey : (1 + C) * Real.sqrt η ^ 2 < Real.sqrt η / 2 := by
    nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - 2 * (1 + C) * Real.sqrt η) hq0]
  have hb : Real.sqrt η / 4 < b η N := by
    linarith [le_abs_self (a η N)]
  refine ⟨by linarith, ?_⟩
  have hpos : 0 < 4 * (1 + C) * Real.sqrt η := by positivity
  rw [abs_div, abs_of_pos (by linarith : 0 < b η N), div_le_iff₀ (by linarith)]
  nlinarith [mul_lt_mul_of_pos_left hb hpos]
