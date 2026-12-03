import OMAStatements.S_mo_350532

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350532.main) := by
  intro h
  classical
  let f : PowerSeries ℚ := PowerSeries.mk fun n => if ∃ t : ℕ, n = 2 ^ t then 1 else 0
  have hf : ∀ p : Polynomial ℚ, p ≠ 0 → ∀ N : ℕ, ∃ m, N ≤ m ∧
      PowerSeries.coeff m (f * (p : PowerSeries ℚ)) ≠ 0 := by
    intro p hp N
    obtain ⟨k, hk⟩ : ∃ k : ℕ, N + p.natDegree < 2 ^ k := ⟨N + p.natDegree, Nat.lt_two_pow_self⟩
    refine ⟨2 ^ k + p.natDegree, by omega, ?_⟩
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (2 ^ k, p.natDegree)]
    · simp only [f, PowerSeries.coeff_mk, Polynomial.coeff_coe]
      rw [if_pos ⟨k, rfl⟩, one_mul]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      simp only at hij
      simp only [f, PowerSeries.coeff_mk, Polynomial.coeff_coe]
      by_cases hj : p.natDegree < j
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero]
      · rw [if_neg, zero_mul]
        rintro ⟨t, rfl⟩
        by_cases hjd : j = p.natDegree
        · apply hne
          subst hjd
          have : 2 ^ t = 2 ^ k := by omega
          rw [this]
        · rcases Nat.lt_or_ge k t with hkt | hkt
          · have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show k + 1 ≤ t by omega)
            rw [pow_succ] at h1
            omega
          · have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hkt
            omega
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (show 2 ^ k + p.natDegree = 2 ^ k + p.natDegree from rfl)) hn
  let φ : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ) := Matrix.of ![![f, -1], ![0, 0]]
  have key := h ℚ 2 φ ?_ ![1, f] ?_
  · have := congrFun key 0
    simp at this
  · intro v hv
    have e0 := congrFun hv 0
    simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0
    have hv0 : v 0 = 0 := by
      by_contra hne
      obtain ⟨m, hm, hc⟩ := hf (v 0) hne ((v 1).natDegree + 1)
      apply hc
      have e1 : f * ((v 0 : Polynomial ℚ) : PowerSeries ℚ) = ((v 1 : Polynomial ℚ) : PowerSeries ℚ) := by
        linear_combination e0
      rw [e1, Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hv1 : v 1 = 0 := by
      rw [hv0] at e0
      simpa using e0
    ext i : 1
    fin_cases i
    · exact hv0
    · exact hv1
  · ext i : 1
    fin_cases i <;> simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
