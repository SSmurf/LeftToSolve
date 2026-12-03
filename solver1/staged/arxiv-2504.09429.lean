import OMAStatements.S_arxiv_2504_09429

open Polynomial OMA.S_arxiv_2504_09429

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09429.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hdiv : ∀ n : ℕ, p ≤ 2 * n → n < p → p ∣ (2 * n).choose n := by
    intro n h1 h2
    have hl := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (2 * n) n p _
    have e1 : 2 * n % p = 2 * n - p := by
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    have e2 : n % p = n := Nat.mod_eq_of_lt h2
    rw [e1, e2, Nat.choose_eq_zero_of_lt (show 2 * n - p < n by omega), zero_mul] at hl
    exact Nat.modEq_zero_iff_dvd.mp hl
  have part1 : ∀ u v : ℕ, u < p → (2 * (u + p * v)).choose (u + p * v) ≡
      (2 * u).choose u * (2 * v).choose v [MOD p] := by
    intro u v hu
    have hl := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (2 * (u + p * v)) (u + p * v) p _
    have e2 : 2 * (u + p * v) = 2 * u + p * (2 * v) := by ring
    rw [e2] at hl
    simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp0, Nat.mod_eq_of_lt hu,
      Nat.div_eq_of_lt hu, zero_add] at hl
    rw [e2]
    rcases Nat.lt_or_ge (2 * u) p with h | h
    · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, zero_add] at hl
      exact hl
    · have h1 : 2 * u % p = 2 * u - p := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.choose_eq_zero_of_lt (show 2 * u - p < u by omega), zero_mul] at hl
      refine hl.trans ?_
      exact (Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_right (hdiv u h hu) _)).symm
  refine ⟨part1, ?_, hdiv, ?_⟩
  · intro u v hu
    have h := (part1 u v hu).pow 2
    rwa [mul_pow] at h
  · intro hp2
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    have hcoeff : ∀ m, (truncation p).coeff m =
        if m < p then ((((2 * m).choose m) ^ 2 : ℕ) : ZMod p) else 0 := by
      intro m
      simp only [truncation, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range]
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hcoeff]
      split_ifs with h
      · rw [ZMod.natCast_eq_zero_iff]
        exact dvd_pow (hdiv N (by omega) h) two_ne_zero
      · rfl
    · rw [hcoeff, if_pos (by omega), Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have h1 := hp.dvd_of_dvd_pow hd
      have hfac : p ∣ (2 * ((p - 1) / 2)).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (show (p - 1) / 2 ≤ 2 * ((p - 1) / 2) by omega)]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h1 _) _
      rw [hp.dvd_factorial] at hfac
      omega
