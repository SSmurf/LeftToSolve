
theorem D_ofNat (n : ℕ) [n.AtLeastTwo] : d⁄dX ℚ (no_index (OfNat.ofNat n) : PowerSeries ℚ) = 0 := by
  have h := (d⁄dX ℚ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)).map_natCast (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

theorem coeff_theta (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem series_facts : ∃ v W : PowerSeries ℚ, v = X * (1 + v ^ 2 + v ^ 4) ∧
    W * (1 - v ^ 2 - 3 * v ^ 4) = 1 ∧
    ∀ (m : ℕ) (k : ℤ), coeff m (F v ((1 + v ^ 2 + v ^ 4) * W) (2 * k - m)) =
      if 0 ≤ k then ((T m k.toNat : ℤ) : ℚ) else 0 := by
  obtain ⟨v, hv⟩ := exists_v
  have hv0 : constantCoeff v = 0 := by rw [hv]; simp
  have hW : (1 - v ^ 2 - 3 * v ^ 4)⁻¹ * (1 - v ^ 2 - 3 * v ^ 4) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [hv0])
  refine ⟨v, _, hv, hW, fun m => tri _ (F_rec v _ hv ?_) m⟩
  linear_combination hW + ((1 - v ^ 2 - 3 * v ^ 4)⁻¹ * (2 * v + 4 * v ^ 3)) * hv

