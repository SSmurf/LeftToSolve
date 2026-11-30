import OMAStatements.S_mo_252465

theorem OMA.solution : type_of% @OMA.S_mo_252465.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · intro d a b hab h
    rw [← zpow_mul]
    have e : a * d = 1 - b * (Nat.totient n : ℤ) := by linarith
    rw [e, zpow_sub, zpow_one, mul_comm b, zpow_mul, zpow_natCast, ZMod.pow_totient, one_zpow,
      inv_one, mul_one]
  · intro d
    exact Int.isCoprime_iff_gcd_eq_one
