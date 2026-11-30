import OMAStatements.S_mo_187377

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187377.main) := by
  intro h
  have h49 := h 49
  have hsplit : (∏ k ∈ Finset.Icc 1 49, (1 - X ^ (k ^ 2) : ℤ[X])) =
      (∏ k ∈ Finset.Icc 1 7, (1 - X ^ (k ^ 2) : ℤ[X])) *
        ∏ k ∈ Finset.Icc 8 49, (1 - X ^ (k ^ 2) : ℤ[X]) := by
    have hset : Finset.Icc 1 49 = Finset.Icc 1 7 ∪ Finset.Icc 8 49 := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 7) (Finset.Icc 8 49) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hset, Finset.prod_union hdisj]
  have hB : ∃ R : ℤ[X], ∏ k ∈ Finset.Icc 8 49, (1 - X ^ (k ^ 2) : ℤ[X]) = 1 + X ^ 64 * R := by
    apply Finset.prod_induction _ (fun p => ∃ R : ℤ[X], p = 1 + X ^ 64 * R)
    · rintro a b ⟨Ra, rfl⟩ ⟨Rb, rfl⟩
      exact ⟨Ra + Rb + X ^ 64 * Ra * Rb, by ring⟩
    · exact ⟨0, by ring⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      obtain ⟨m, hm⟩ : ∃ m, k ^ 2 = 64 + m := ⟨k ^ 2 - 64, by
        have : 8 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk.1 2
        omega⟩
      refine ⟨-X ^ m, ?_⟩
      rw [hm, pow_add]
      ring
  obtain ⟨R, hR⟩ := hB
  have hA : (∏ k ∈ Finset.Icc 1 7, (1 - X ^ (k ^ 2) : ℤ[X])).coeff 49 = -2 := by
    have e1 : ∀ k : ℕ, (1 - X ^ (k ^ 2) : ℤ[X]) = C (-1) * X ^ (k ^ 2) + 1 := by
      intro k; rw [map_neg, map_one]; ring
    simp_rw [e1]
    rw [Finset.prod_add]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum, ← C_pow, finsetSum_coeff, coeff_C_mul_X_pow]
    decide +kernel
  have e : ∀ A : ℤ[X], A * (1 + X ^ 64 * R) = A + X ^ 64 * (A * R) := fun A => by ring
  rw [hsplit, hR, e, coeff_add, coeff_X_pow_mul', if_neg (by norm_num), add_zero, hA] at h49
  simp at h49
