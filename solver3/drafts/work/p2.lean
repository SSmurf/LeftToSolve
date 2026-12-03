
/-- Path weights on the nonnegative side: alternate the factors `X * A` and `X * B`. -/
noncomputable def rho (A B : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | j + 1 => rho A B j * X * (if j % 2 = 0 then A else B)

theorem rho_rec (A B : PowerSeries ℚ) (hA : A = 1 + X ^ 2 * A + X ^ 2 * A * B)
    (hB : B = 1 + X ^ 2 * A * B) (i : ℕ) :
    rho A B (i + 1) = X * (rho A B i + rho A B (i + 2)) +
      (if (i + 1) % 2 = 1 then X ^ 2 * rho A B (i + 1) else 0) := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have h1 : (i + 1) % 2 = 1 := by omega
    simp only [rho, h, h1, if_true]
    simp only [show ¬ ((1 : ℕ) = 0) by decide, if_false]
    linear_combination (rho A B i * X) * hA
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp only [rho, h, h1, if_true]
    simp only [show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((0 : ℕ) = 1) by decide, if_false]
    linear_combination (rho A B i * X) * hB

theorem rho_odd (A B : PowerSeries ℚ) (m : ℕ) :
    rho A B (2 * m + 1) = (X ^ 2 * A * B) ^ m * (X * A) := by
  induction m with
  | zero => simp [rho]
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by ring
    have h1 : (2 * m + 1 + 1) % 2 = 0 := by omega
    have h2 : ¬ ((2 * m + 1) % 2 = 0) := by omega
    rw [e, rho, rho, if_pos h1, if_neg h2, ih]
    ring

/-- The generating series of the column at signed distance `d` from the middle. -/
noncomputable def Phi (c A B E : PowerSeries ℚ) (d : ℤ) : PowerSeries ℚ :=
  if 0 ≤ d then E * rho A B d.toNat else E * (X * c) ^ (-d).toNat

theorem Phi_nat (c A B E : PowerSeries ℚ) (j : ℕ) : Phi c A B E (j : ℤ) = E * rho A B j := by
  simp [Phi]

theorem Phi_neg (c A B E : PowerSeries ℚ) (e : ℕ) :
    Phi c A B E (-(e : ℤ)) = E * (X * c) ^ e := by
  cases e with
  | zero => simp [Phi, rho]
  | succ e =>
    have h : ¬ ((0 : ℤ) ≤ -((e + 1 : ℕ) : ℤ)) := by omega
    simp only [Phi, if_neg h, neg_neg, Int.toNat_natCast]

theorem Phi_rec (c A B E : PowerSeries ℚ)
    (hc : c = 1 + X ^ 2 * c ^ 2) (hA : A = 1 + X ^ 2 * A + X ^ 2 * A * B)
    (hB : B = 1 + X ^ 2 * A * B) (hE : E * (1 - X ^ 2 * A - X ^ 2 * c) = 1) (d : ℤ) :
    Phi c A B E d = (if d = 0 then 1 else 0) + X * (Phi c A B E (d - 1) + Phi c A B E (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * Phi c A B E d else 0) := by
  obtain ⟨m, rfl | rfl⟩ := d.eq_nat_or_neg
  · cases m with
    | zero =>
      have e1 : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
      have e2 : ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
      rw [e1, e2, Phi_nat, Phi_nat, Phi_neg]
      simp [rho]
      linear_combination hE
    | succ i =>
      have e1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
      have e2 : ((i + 1 : ℕ) : ℤ) + 1 = ((i + 2 : ℕ) : ℤ) := by push_cast; ring
      have e0 : ¬ (((i + 1 : ℕ) : ℤ) = 0) := by omega
      have hr := rho_rec A B hA hB i
      rw [e1, e2, Phi_nat, Phi_nat, Phi_nat, if_neg e0]
      by_cases h : (i + 1) % 2 = 1
      · have h' : ((i + 1 : ℕ) : ℤ) % 2 = 1 ∧ 1 ≤ ((i + 1 : ℕ) : ℤ) := by omega
        rw [if_pos h] at hr
        rw [if_pos h']
        linear_combination E * hr
      · have h' : ¬ (((i + 1 : ℕ) : ℤ) % 2 = 1 ∧ 1 ≤ ((i + 1 : ℕ) : ℤ)) := by omega
        rw [if_neg h] at hr
        rw [if_neg h']
        linear_combination E * hr
  · cases m with
    | zero =>
      have e1 : -((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
      have e2 : -((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
      have e3 : -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := by norm_num
      rw [e1, e2, e3, Phi_nat, Phi_nat, Phi_neg]
      simp [rho]
      linear_combination hE
    | succ e =>
      have e1 : -((e + 1 : ℕ) : ℤ) - 1 = -((e + 2 : ℕ) : ℤ) := by push_cast; ring
      have e2 : -((e + 1 : ℕ) : ℤ) + 1 = -((e : ℕ) : ℤ) := by push_cast; ring
      have e0 : ¬ (-((e + 1 : ℕ) : ℤ) = 0) := by omega
      have h' : ¬ ((-((e + 1 : ℕ) : ℤ)) % 2 = 1 ∧ 1 ≤ -((e + 1 : ℕ) : ℤ)) := by omega
      rw [e1, e2, Phi_neg, Phi_neg, Phi_neg, if_neg e0, if_neg h']
      linear_combination (E * (X * c) ^ e * X) * hc

end KimberlingA026765
