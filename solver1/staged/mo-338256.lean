import OMAStatements.S_mo_338256

theorem OMA.solution : type_of% @OMA.S_mo_338256.main := by
  intro m n hn
  constructor
  · intro h
    haveI : NeZero n := ⟨by omega⟩
    have h1 := h (Multiplicative (ZMod n)) (by simp [ZMod.card]) (Multiplicative.ofAdd 1)
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one] at h1
    have h2 : ((m : ℕ) : ZMod n) = 0 := ofAdd_eq_one.1 h1
    exact (CharP.cast_eq_zero_iff (ZMod n) n m).1 h2
  · rintro ⟨k, rfl⟩ G _ _ hG g
    rw [pow_mul, ← hG, pow_card_eq_one, one_pow]
