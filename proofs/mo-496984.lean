import OMAStatements.S_mo_496984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496984.main := by
  rintro ⟨F, g, hg, hsq⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z ∈ (F : Set ℂ), ‖z‖ ≤ C :=
    F.finite_toSet.isBounded.exists_norm_le
  have hRpos : (0 : ℝ) < max C 0 + 1 := by linarith [le_max_right C 0]
  have hRC : C < max C 0 + 1 := by linarith [le_max_left C 0]
  have hmem : ∀ θ : ℝ, ((max C 0 + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ∉ F := by
    intro θ hin
    have h1 := hC _ (Finset.mem_coe.mpr hin)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hRpos.le] at h1
    linarith
  have hgc : ContinuousOn g (F : Set ℂ)ᶜ := hg.continuousOn
  have hcont : Continuous (fun θ : ℝ => g (((max C 0 + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))) :=
    hgc.comp_continuous (by fun_prop) (fun θ => hmem θ)
  have hk : Continuous (fun θ : ℝ => g (((max C 0 + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) *
      Complex.exp (-(θ * Complex.I) / 2)) := hcont.mul (by fun_prop)
  have hk2 : ∀ θ : ℝ, (g (((max C 0 + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) *
      Complex.exp (-(θ * Complex.I) / 2)) ^ 2 = ((max C 0 + 1 : ℝ) : ℂ) := by
    intro θ
    rw [mul_pow, hsq _ (hmem θ), ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    have : (θ : ℂ) * Complex.I + ((2 : ℕ) : ℂ) * (-(θ * Complex.I) / 2) = 0 := by
      push_cast
      ring
    rw [this, Complex.exp_zero, mul_one]
  have hre : ∀ θ : ℝ, (g (((max C 0 + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) *
      Complex.exp (-(θ * Complex.I) / 2)).re ≠ 0 := by
    intro θ h0
    have h := congrArg Complex.re (hk2 θ)
    rw [sq, Complex.mul_re, h0, Complex.ofReal_re] at h
    nlinarith [mul_self_nonneg (g (((max C 0 + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) *
      Complex.exp (-(θ * Complex.I) / 2)).im]
  have hk0 : g (((max C 0 + 1 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I) / 2) =
      -(g (((max C 0 + 1 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(((0 : ℝ) : ℂ) * Complex.I) / 2)) := by
    have e1 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    have e2 : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I) / 2) = -1 := by
      have : -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) / 2 = -(Real.pi * Complex.I) := by
        push_cast
        ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [e1, e2]
    simp
  have hu : ContinuousOn (fun θ : ℝ => (g (((max C 0 + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) *
      Complex.exp (-(θ * Complex.I) / 2)).re) (Set.Icc 0 (2 * Real.pi)) :=
    (Complex.continuous_re.comp hk).continuousOn
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hval := congrArg Complex.re hk0
  rw [Complex.neg_re] at hval
  rcases lt_or_gt_of_ne (hre 0) with hneg | hpos
  · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc h2pi hu
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hneg.le, by rw [hval]; linarith⟩)
    exact hre θ hθ
  · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' h2pi hu
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [hval]; linarith, hpos.le⟩)
    exact hre θ hθ
