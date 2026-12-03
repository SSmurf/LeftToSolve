
section Columns

variable (F : ℤ → PowerSeries ℚ)

theorem co0
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)) (d : ℤ) :
    coeff 0 (F d) = if d = 0 then 1 else 0 := by
  have h := congrArg (coeff 0) (hF d)
  rw [h]
  split_ifs <;> simp

theorem co1
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)) (d : ℤ) :
    coeff 1 (F d) = (if d = 1 then 1 else 0) + (if d = -1 then 1 else 0) := by
  have h := congrArg (coeff 1) (hF d)
  have hX : ∀ p : PowerSeries ℚ, coeff 1 (X * p) = coeff 0 p := fun p => coeff_succ_X_mul 0 p
  have hX2 : ∀ p : PowerSeries ℚ, coeff 1 (X ^ 2 * p) = 0 := fun p => by
    rw [coeff_X_pow_mul']; simp
  have hi : coeff 1 ((if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0) : PowerSeries ℚ) = 0 := by
    split_ifs
    · exact hX2 _
    · simp
  have hj : coeff 1 ((if d = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have e1 : d - 1 = 0 ↔ d = 1 := by omega
  have e2 : d + 1 = 0 ↔ d = -1 := by omega
  rw [h, map_add, map_add, hX, map_add, co0 F hF, co0 F hF, hi, hj]
  simp only [e1, e2]
  ring

theorem co2
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)) (n : ℕ) (d : ℤ) :
    coeff (n + 2) (F d) = coeff (n + 1) (F (d - 1)) + coeff (n + 1) (F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then coeff n (F d) else 0) := by
  have h := congrArg (coeff (n + 2)) (hF d)
  have hX : ∀ p : PowerSeries ℚ, coeff (n + 2) (X * p) = coeff (n + 1) p :=
    fun p => coeff_succ_X_mul (n + 1) p
  have hX2 : ∀ p : PowerSeries ℚ, coeff (n + 2) (X ^ 2 * p) = coeff n p := fun p => by
    rw [coeff_X_pow_mul']; simp
  have hi : coeff (n + 2) ((if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0) : PowerSeries ℚ) =
      if d % 2 = 1 ∧ 1 ≤ d then coeff n (F d) else 0 := by
    split_ifs
    · exact hX2 _
    · simp
  have hj : coeff (n + 2) ((if d = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  rw [h, map_add, map_add, hX, map_add, hi, hj]
  ring

theorem tri
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)) (n : ℕ) :
    ∀ k : ℤ, ((triangle n k : ℕ) : ℚ) = coeff n (F ((n : ℤ) - 2 * k)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro k
    rw [co0 F hF]
    by_cases hk : k = 0
    · subst hk; simp [triangle]
    · have h : ¬ (((0 : ℕ) : ℤ) - 2 * k = 0) := by omega
      rw [if_neg h]
      simp [triangle, hk]
  | one =>
    intro k
    rw [co1 F hF]
    by_cases hk : k = 0
    · subst hk; simp [triangle]
    · by_cases hk1 : k = 1
      · subst hk1; simp [triangle]
      · have h1 : ¬ (((1 : ℕ) : ℤ) - 2 * k = 1) := by omega
        have h2 : ¬ (((1 : ℕ) : ℤ) - 2 * k = -1) := by omega
        rw [if_neg h1, if_neg h2]
        simp [triangle, hk, hk1]
  | more n ih0 ih1 =>
    intro k
    have e1 : ((n + 2 : ℕ) : ℤ) - 2 * k - 1 = ((n + 1 : ℕ) : ℤ) - 2 * k := by push_cast; ring
    have e2 : ((n + 2 : ℕ) : ℤ) - 2 * k + 1 = ((n + 1 : ℕ) : ℤ) - 2 * (k - 1) := by
      push_cast; ring
    have e3 : ((n + 2 : ℕ) : ℤ) - 2 * k = (n : ℤ) - 2 * (k - 1) := by push_cast; ring
    rw [co2 F hF, e1, e2, ← ih1 k, ← ih1 (k - 1)]
    simp only [triangle]
    by_cases h : n % 2 = 1 ∧ 2 * k ≤ ((n + 1 : ℕ) : ℤ)
    · have h' : (((n + 2 : ℕ) : ℤ) - 2 * k) % 2 = 1 ∧ 1 ≤ ((n + 2 : ℕ) : ℤ) - 2 * k := by omega
      rw [if_pos h, if_pos h', e3, ← ih0 (k - 1)]
      push_cast; ring
    · have h' : ¬ ((((n + 2 : ℕ) : ℤ) - 2 * k) % 2 = 1 ∧ 1 ≤ ((n + 2 : ℕ) : ℤ) - 2 * k) := by
        omega
      rw [if_neg h, if_neg h']
      push_cast; ring

theorem par
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)) (n : ℕ) :
    ∀ d : ℤ, ((n : ℤ) - d) % 2 = 1 → coeff n (F d) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro d hd
    rw [co0 F hF, if_neg (by omega)]
  | one =>
    intro d hd
    rw [co1 F hF, if_neg (by omega), if_neg (by omega), add_zero]
  | more n ih0 ih1 =>
    intro d hd
    rw [co2 F hF, ih1 (d - 1) (by omega), ih1 (d + 1) (by omega)]
    split_ifs
    · rw [ih0 d (by omega)]; ring
    · ring

end Columns

theorem prefixSum_eq (f : ℕ → ℕ) (m : ℕ) : prefixSum f m = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [prefixSum]
  | succ m ih => rw [prefixSum, ih, Finset.sum_range_succ]

theorem supp (n : ℕ) : ∀ k : ℤ, (k < 0 ∨ (n : ℤ) < k) → triangle n k = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro k hk
    have : ¬ (k = 0) := by omega
    simp [triangle, this]
  | one =>
    intro k hk
    have : ¬ (k = 0 ∨ k = 1) := by omega
    simp [triangle, this]
  | more n ih0 ih1 =>
    intro k hk
    simp only [triangle]
    rw [ih1 (k - 1) (by omega), ih1 k (by omega)]
    split_ifs
    · rw [ih0 (k - 1) (by omega)]
    · rfl

theorem rowSum_succ_succ (n : ℕ) :
    rowSum (n + 2) = 2 * rowSum (n + 1) + ∑ k ∈ Finset.range (n + 3),
      (if n % 2 = 1 ∧ 2 * (k : ℤ) ≤ ((n + 1 : ℕ) : ℤ) then triangle n ((k : ℤ) - 1) else 0) := by
  have h1 : ∑ k ∈ Finset.range (n + 3), triangle (n + 1) ((k : ℤ) - 1) =
      ∑ k ∈ Finset.range (n + 2), triangle (n + 1) (k : ℤ) := by
    rw [Finset.sum_range_succ']
    have h0 : triangle (n + 1) (((0 : ℕ) : ℤ) - 1) = 0 := supp _ _ (by omega)
    rw [h0, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    push_cast; ring
  have h2 : ∑ k ∈ Finset.range (n + 3), triangle (n + 1) (k : ℤ) =
      ∑ k ∈ Finset.range (n + 2), triangle (n + 1) (k : ℤ) := by
    rw [Finset.sum_range_succ, supp (n + 1) _ (by omega), add_zero]
  unfold rowSum
  rw [prefixSum_eq, prefixSum_eq]
  simp only [triangle]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
  ring

theorem Hs_coeff (c A B E D : PowerSeries ℚ) (hD : D * (1 - X ^ 2 * A * B) = 1) (n M : ℕ)
    (hM : n < 2 * M + 1) :
    coeff n (E * X * A * D) =
      ∑ m ∈ Finset.range M, coeff n (Phi c A B E ((2 * m + 1 : ℕ) : ℤ)) := by
  have hg : (1 - X ^ 2 * A * B) * ∑ m ∈ Finset.range M, (X ^ 2 * A * B) ^ m =
      1 - (X ^ 2 * A * B) ^ M := mul_neg_geom_sum _ M
  have hsum : ∑ m ∈ Finset.range M, Phi c A B E ((2 * m + 1 : ℕ) : ℤ) =
      E * X * A * ∑ m ∈ Finset.range M, (X ^ 2 * A * B) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Phi_nat, rho_odd]
    ring
  have hsplit : E * X * A * D = ∑ m ∈ Finset.range M, Phi c A B E ((2 * m + 1 : ℕ) : ℤ) +
      X ^ (2 * M + 1) * (E * A * (A * B) ^ M * D) := by
    rw [hsum]
    linear_combination (E * X * A * ∑ m ∈ Finset.range M, (X ^ 2 * A * B) ^ m) * hD -
      (E * X * A * D) * hg
  rw [hsplit, map_add, map_sum, coeff_X_pow_mul', if_neg (by omega), add_zero]

end KimberlingA026765

open PowerSeries OMA.S_oeis_a026765 KimberlingA026765 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026765.main := by
  obtain ⟨c, A, B, E, D, hc, hA, hB, hBA, hE, hD⟩ := exists_series
  have hF := Phi_rec c A B E hc hA hB hE
  have hG : rowGF * (1 - 2 * X) = 1 + X ^ 2 * (E * X * A * D) := by
    rw [show rowGF * (1 - 2 * X) = rowGF - (rowGF * X + rowGF * X) by ring]
    ext n
    rcases n with _ | _ | n
    · simp [rowGF, rowSum, prefixSum, triangle]
    · have h1 : coeff 1 (rowGF * X) = coeff 0 rowGF := coeff_succ_mul_X 0 rowGF
      have h2 : coeff 1 (X ^ 2 * (E * X * A * D)) = 0 := by rw [coeff_X_pow_mul']; simp
      rw [map_sub, map_add, map_add, h1, h2]
      simp [rowGF, rowSum, prefixSum, triangle, coeff_one]
    · have h1 : coeff (n + 2) (rowGF * X) = coeff (n + 1) rowGF := coeff_succ_mul_X (n + 1) rowGF
      have h2 : coeff (n + 2) (X ^ 2 * (E * X * A * D)) = coeff n (E * X * A * D) := by
        rw [coeff_X_pow_mul']; simp
      have h3 : coeff (n + 2) (1 : PowerSeries ℚ) = 0 := by simp [coeff_one]
      rw [map_sub, map_add, map_add, h1, h2, h3, zero_add]
      simp only [rowGF, coeff_mk]
      rw [rowSum_succ_succ n]
      obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
      · have hz : ∑ k ∈ Finset.range (2 * t + 3),
            (if (2 * t) % 2 = 1 ∧ 2 * (k : ℤ) ≤ ((2 * t + 1 : ℕ) : ℤ) then
              triangle (2 * t) ((k : ℤ) - 1) else 0) = 0 :=
          Finset.sum_eq_zero (fun k _ => if_neg (by omega))
        have he : coeff (2 * t) (E * X * A * D) = 0 := by
          rw [Hs_coeff c A B E D hD (2 * t) (t + 1) (by omega)]
          exact Finset.sum_eq_zero (fun m _ => par _ hF _ _ (by omega))
        rw [hz, he]
        push_cast; ring
      · have hz : ∑ k ∈ Finset.range (2 * t + 1 + 3),
            (if (2 * t + 1) % 2 = 1 ∧ 2 * (k : ℤ) ≤ ((2 * t + 1 + 1 : ℕ) : ℤ) then
              triangle (2 * t + 1) ((k : ℤ) - 1) else 0) =
            ∑ k ∈ Finset.range (t + 2), triangle (2 * t + 1) ((k : ℤ) - 1) := by
          have hsub : Finset.range (t + 2) ⊆ Finset.range (2 * t + 1 + 3) := by
            intro k hk
            simp only [Finset.mem_range] at hk ⊢
            omega
          rw [← Finset.sum_subset hsub (fun k _ hk => if_neg (by
            simp only [Finset.mem_range] at hk; omega))]
          exact Finset.sum_congr rfl (fun k hk => if_pos (by
            simp only [Finset.mem_range] at hk; omega))
        have ho : coeff (2 * t + 1) (E * X * A * D) =
            ∑ k ∈ Finset.range (t + 2), ((triangle (2 * t + 1) ((k : ℤ) - 1) : ℕ) : ℚ) := by
          rw [Hs_coeff c A B E D hD (2 * t + 1) (t + 2) (by omega), ← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          simp only [Finset.mem_range] at hk
          rw [tri _ hF]
          congr 2
          omega
        rw [hz, ho]
        push_cast; ring
  have hW := key_algebra c A B E D hc hB hBA hE hD
  have h12 : (1 - 2 * X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have hY : (1 - 2 * X) * (1 + 2 * X * rowGF) = 1 + 2 * X ^ 3 * (E * X * A * D) := by
    linear_combination 2 * X * hG
  apply mul_left_cancel₀ h12
  calc (1 - 2 * X) * ((1 - 2 * X) * (1 - 5 * X ^ 2) * (1 + 2 * X * rowGF) ^ 2)
      = (1 - 5 * X ^ 2) * ((1 - 2 * X) * (1 + 2 * X * rowGF)) ^ 2 := by ring
    _ = (1 - 5 * X ^ 2) * (1 + 2 * X ^ 3 * (E * X * A * D)) ^ 2 := by rw [hY]
    _ = (1 - 4 * X ^ 2) * (1 - X ^ 2) := hW
    _ = (1 - 2 * X) * ((1 + 2 * X) * (1 - X ^ 2)) := by ring
