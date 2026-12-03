import OMAStatements.S_arxiv_2111_07791

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07791.main := by
  intro x a hx
  by_cases ha : a < Real.exp 1
  · exact lt_max_of_lt_left ha
  · push_neg at ha
    apply lt_max_of_lt_right
    have he : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
    have ha0 : 0 < a := lt_of_lt_of_le he ha
    have hL1 : 1 ≤ Real.log a := by
      rw [← Real.log_exp 1]; exact Real.log_le_log he ha
    have hL0 : 0 < Real.log a := by linarith
    have hLe : Real.log a ≤ a / Real.exp 1 := by
      have := Real.log_le_sub_one_of_pos (div_pos ha0 he)
      rw [Real.log_div ha0.ne' he.ne', Real.log_exp] at this
      linarith
    have he2 : (2:ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ); linarith
    have hye : Real.exp 1 ≤ a / Real.log a := by
      rw [le_div_iff₀ hL0]
      calc Real.exp 1 * Real.log a ≤ Real.exp 1 * (a / Real.exp 1) := by gcongr
        _ = a := by field_simp
    have hy0 : 0 < a / Real.log a := lt_of_lt_of_le he hye
    have hlogy : 1 ≤ Real.log (a / Real.log a) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log he hye
    have hlogy' : Real.log (a / Real.log a) = Real.log a - Real.log (Real.log a) := by
      rw [Real.log_div ha0.ne' hL0.ne']
    have hlogL : Real.log (Real.log a) ≤ Real.log a / 2 := by
      have := Real.log_le_sub_one_of_pos (div_pos hL0 he)
      rw [Real.log_div hL0.ne' he.ne', Real.log_exp] at this
      have : Real.log a / Real.exp 1 ≤ Real.log a / 2 :=
        div_le_div_of_nonneg_left hL0.le (by norm_num) he2
      linarith
    have h1 : a ≤ 2 * (a / Real.log a) * Real.log (a / Real.log a) := by
      have : 2 * (a / Real.log a) * Real.log (a / Real.log a)
          = 2 * a * (Real.log a - Real.log (Real.log a)) / Real.log a := by
        rw [hlogy']; ring
      rw [this, le_div_iff₀ hL0]
      nlinarith
    have hx0 : 0 < x := lt_trans hy0 hx
    have h2 : Real.log (a / Real.log a) < Real.log x := Real.log_lt_log hy0 hx
    have hlx : 0 < Real.log x := by linarith
    have h3 : 2 * (a / Real.log a) * Real.log (a / Real.log a) < 2 * x * Real.log x := by
      nlinarith [mul_pos (sub_pos.2 hx) hlx, mul_pos hy0 (sub_pos.2 h2)]
    linarith
