import OMAStatements.S_mo_319719

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hmono : StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) := by
    apply strictMono_nat_of_lt_succ
    intro k
    show ((k : ℚ) + 1) * harmonic k < (((k + 1 : ℕ) : ℚ) + 1) * harmonic (k + 1)
    rw [harmonic_succ]
    have h0 : (0 : ℚ) ≤ harmonic k := by
      unfold harmonic
      positivity
    have ht : (0 : ℚ) < ((k + 1 : ℕ) : ℚ)⁻¹ := by positivity
    have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
    push_cast at ht ⊢
    nlinarith [mul_pos (by positivity : (0 : ℚ) < (k : ℚ) + 1 + 1) ht]
  refine ⟨hmono, fun c n m hn hm => hmono.injective ?_⟩
  show ((n : ℚ) + 1) * harmonic n = ((m : ℚ) + 1) * harmonic m
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [hn, hm]
  field_simp
