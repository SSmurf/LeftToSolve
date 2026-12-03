
section Green

variable (v A : PowerSeries ℚ)

/-- Columns to the right of the diagonal, shifted by two. -/
noncomputable def H : ℕ → PowerSeries ℚ
  | 0 => A * v ^ 2
  | 1 => A * v
  | 2 => A
  | n + 3 => v * (H n + v * H (n + 1) + (1 + v ^ 2) * H (n + 2))

/-- The Green function of the recursion `g d = [d = 0] + X * (g (d+1) + g (d-1) + g (d-3))`. -/
noncomputable def G (d : ℤ) : PowerSeries ℚ :=
  if -2 ≤ d then H v A (d + 2).toNat else A * v ^ (-d).toNat

theorem G_nonpos (n : ℕ) : G v A (-(n : ℤ)) = A * v ^ n := by
  unfold G
  split_ifs with h
  · obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    all_goals simp [H]
  · simp

theorem G_pos (n : ℕ) : G v A ((n : ℤ) - 2) = H v A n := by
  unfold G
  rw [if_pos (by omega)]
  congr 1
  omega

theorem G_rec (hv : v = X * (1 + v ^ 2 + v ^ 4)) (hA : A * (1 - X * (2 * v + 4 * v ^ 3)) = 1)
    (d : ℤ) : G v A d = (if d = 0 then 1 else 0) +
      X * (G v A (d + 1) + G v A (d - 1) + G v A (d - 3)) := by
  rcases lt_trichotomy d 0 with h | rfl | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = -((n + 1 : ℕ) : ℤ) := ⟨(-d - 1).toNat, by omega⟩
    have e1 : -((n + 1 : ℕ) : ℤ) + 1 = -((n : ℕ) : ℤ) := by push_cast; ring
    have e2 : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
    have e3 : -((n + 1 : ℕ) : ℤ) - 3 = -((n + 4 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3, G_nonpos, G_nonpos, G_nonpos, G_nonpos, if_neg (by omega)]
    linear_combination (A * v ^ n) * hv
  · have g0 : G v A 0 = A := by simpa using G_nonpos v A 0
    have g1 : G v A (0 + 1) = H v A 3 := by
      have := G_pos v A 3
      norm_num at this
      simpa using this
    have g2 : G v A (0 - 1) = A * v := by simpa using G_nonpos v A 1
    have g3 : G v A (0 - 3) = A * v ^ 3 := by simpa using G_nonpos v A 3
    have h3 : H v A 3 = v * (A * v ^ 2 + v * (A * v) + (1 + v ^ 2) * A) := rfl
    rw [g0, g1, g2, g3, h3, if_pos rfl]
    linear_combination hA
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = ((n + 3 : ℕ) : ℤ) - 2 := ⟨(d - 1).toNat, by omega⟩
    have e1 : ((n + 3 : ℕ) : ℤ) - 2 + 1 = ((n + 4 : ℕ) : ℤ) - 2 := by push_cast; ring
    have e2 : ((n + 3 : ℕ) : ℤ) - 2 - 1 = ((n + 2 : ℕ) : ℤ) - 2 := by push_cast; ring
    have e3 : ((n + 3 : ℕ) : ℤ) - 2 - 3 = ((n : ℕ) : ℤ) - 2 := by push_cast; ring
    have R1 : H v A (n + 3) = v * (H v A n + v * H v A (n + 1) + (1 + v ^ 2) * H v A (n + 2)) :=
      rfl
    have R2 : H v A (n + 4) =
        v * (H v A (n + 1) + v * H v A (n + 2) + (1 + v ^ 2) * H v A (n + 3)) := rfl
    rw [if_neg (by omega), e1, e2, e3, G_pos, G_pos, G_pos, G_pos]
    linear_combination (1 - X * v - X * v ^ 3) * R1 - X * R2 +
      (H v A n + v * H v A (n + 1) + (1 + v ^ 2) * H v A (n + 2)) * hv

/-- The columns of the triangle A025177. -/
noncomputable def F (d : ℤ) : PowerSeries ℚ := G v A d - X * G v A (d - 1)

theorem F_rec (hv : v = X * (1 + v ^ 2 + v ^ 4)) (hA : A * (1 - X * (2 * v + 4 * v ^ 3)) = 1)
    (d : ℤ) : F v A d = (if d = 0 then 1 else 0) +
      X * (F v A (d + 1) + F v A (d - 1) + F v A (d - 3) - (if d = 1 then 1 else 0)) := by
  unfold F
  have h1 := G_rec v A hv hA d
  have h2 := G_rec v A hv hA (d - 1)
  have e1 : d - 1 + 1 = d := by ring
  have e3 : d - 1 - 3 = d - 3 - 1 := by ring
  have e4 : d + 1 - 1 = d := by ring
  have i1 : (if d - 1 = 0 then (1 : PowerSeries ℚ) else 0) = if d = 1 then 1 else 0 := by
    split_ifs <;> first | rfl | omega
  rw [e1, e3, i1] at h2
  rw [e4]
  linear_combination h1 - X * h2

end Green

section Columns

variable (F : ℤ → PowerSeries ℚ)

theorem co0
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) +
      X * (F (d + 1) + F (d - 1) + F (d - 3) - (if d = 1 then 1 else 0))) (d : ℤ) :
    coeff 0 (F d) = if d = 0 then 1 else 0 := by
  have h := congrArg (coeff 0) (hF d)
  rw [h]
  split_ifs <;> simp

theorem cs0
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) +
      X * (F (d + 1) + F (d - 1) + F (d - 3) - (if d = 1 then 1 else 0))) (d : ℤ) :
    coeff 1 (F d) = coeff 0 (F (d + 1)) + coeff 0 (F (d - 1)) + coeff 0 (F (d - 3)) -
      (if d = 1 then 1 else 0) := by
  have h := congrArg (coeff (0 + 1)) (hF d)
  have hj : coeff (0 + 1) ((if d = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have hi : coeff 0 ((if d = 1 then 1 else 0) : PowerSeries ℚ) = if d = 1 then 1 else 0 := by
    split_ifs <;> simp
  rw [map_add, coeff_succ_X_mul, map_sub, map_add, map_add, hj, hi] at h
  rw [h]
  ring

theorem cs1
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) +
      X * (F (d + 1) + F (d - 1) + F (d - 3) - (if d = 1 then 1 else 0))) (n : ℕ) (d : ℤ) :
    coeff (n + 1 + 1) (F d) =
      coeff (n + 1) (F (d + 1)) + coeff (n + 1) (F (d - 1)) + coeff (n + 1) (F (d - 3)) := by
  have h := congrArg (coeff (n + 1 + 1)) (hF d)
  have hj : coeff (n + 1 + 1) ((if d = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have hi : coeff (n + 1) ((if d = 1 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  rw [map_add, coeff_succ_X_mul, map_sub, map_add, map_add, hj, hi] at h
  rw [h]
  ring

theorem tri
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) +
      X * (F (d + 1) + F (d - 1) + F (d - 3) - (if d = 1 then 1 else 0))) (m : ℕ) :
    ∀ k : ℤ, coeff m (F (2 * k - m)) = if 0 ≤ k then ((T m k.toNat : ℤ) : ℚ) else 0 := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro k
    have hT0 : ∀ j : ℕ, T 0 j = if j = 0 then 1 else 0 := fun j => rfl
    rw [co0 F hF, hT0]
    push_cast
    split_ifs <;> first | (exfalso; omega) | (simp; done)
  | one =>
    intro k
    have hT1 : ∀ j : ℕ, T 1 j = if j = 0 ∨ j = 2 then 1 else 0 := fun j => rfl
    rw [cs0 F hF, co0 F hF, co0 F hF, co0 F hF, hT1]
    push_cast
    split_ifs <;> first | (exfalso; omega) | (norm_num; done)
  | more m _ ih =>
    intro k
    have e1 : 2 * k - ((m + 1 + 1 : ℕ) : ℤ) + 1 = 2 * k - ((m + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have e2 : 2 * k - ((m + 1 + 1 : ℕ) : ℤ) - 1 = 2 * (k - 1) - ((m + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have e3 : 2 * k - ((m + 1 + 1 : ℕ) : ℤ) - 3 = 2 * (k - 2) - ((m + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hT : ∀ j : ℕ, T (m + 1 + 1) j = T (m + 1) j +
        (if 1 ≤ j then T (m + 1) (j - 1) else 0) + (if 2 ≤ j then T (m + 1) (j - 2) else 0) :=
      fun j => rfl
    have t1 : (k - 1).toNat = k.toNat - 1 := by omega
    have t2 : (k - 2).toNat = k.toNat - 2 := by omega
    rw [cs1 F hF m, e1, e2, e3, ih, ih, ih, hT, t1, t2]
    push_cast
    split_ifs <;> first | (exfalso; omega) | (simp; done)

end Columns

end TrinomialDiagonal
