import OMAStatements.S_mo_414360

theorem OMA.solution : type_of% @OMA.S_mo_414360.main := by
  intro R _ _ hu
  have h2 : (2 : R) = 0 := by
    have h : ((-1 : Rˣ) : R) = ((1 : Rˣ) : R) := by rw [hu (-1)]
    simp only [Units.val_neg, Units.val_one] at h
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by rw [h]
      _ = 0 := neg_add_cancel 1
  refine ⟨CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨s, hs⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson (1 + x) (by simpa using hx)
  rw [Submodule.mem_bot, sub_eq_zero] at hs
  have e : s + s * x = 1 := by rw [← hs, mul_add, mul_one]
  have hs1 : s - 1 ∈ Ideal.jacobson (⊥ : Ideal R) := by
    have h3 : s - 1 = -(s * x) := by rw [← e]; abel
    rw [h3]
    exact neg_mem (Ideal.mul_mem_left _ s hx)
  obtain ⟨t, ht⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson s hs1
  rw [Submodule.mem_bot, sub_eq_zero] at ht
  have ht' : t = 1 + x := by
    calc t = t * (s * (1 + x)) := by rw [hs, mul_one]
      _ = (t * s) * (1 + x) := (mul_assoc _ _ _).symm
      _ = 1 + x := by rw [ht, one_mul]
  have hu2 := congrArg Units.val (hu ⟨1 + x, s, by rw [← ht']; exact ht, hs⟩)
  simpa using hu2
