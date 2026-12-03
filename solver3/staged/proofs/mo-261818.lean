import OMAStatements.S_mo_261818
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_261818.main := by
  intro x hx
  set f : ℝ → ℝ := fun y => 1 + 1 / y with hf
  set φ : ℝ := (1 + Real.sqrt 5) / 2 with hφ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hφ1 : 1 < φ := by rw [hφ]; linarith
  have hφ2 : φ ^ 2 = φ + 1 := by rw [hφ]; nlinarith
  have hpos : ∀ n, 0 < f^[n] x := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [hf]
      positivity
  have hge : ∀ n, 1 ≤ f^[n + 1] x := by
    intro n
    rw [Function.iterate_succ_apply']
    simp only [hf]
    have : 0 < 1 / f^[n] x := one_div_pos.2 (hpos n)
    linarith
  have hstep : ∀ n, |f^[n + 2] x - φ| ≤ |f^[n + 1] x - φ| * φ⁻¹ := by
    intro n
    rw [Function.iterate_succ_apply' f (n + 1)]
    have ha : 1 ≤ f^[n + 1] x := hge n
    generalize f^[n + 1] x = a at ha
    have e : (f a - φ) * (a * φ) = φ - a := by
      simp only [hf]
      have : (1 + 1 / a - φ) * (a * φ) = a * φ + φ - a * φ ^ 2 := by
        field_simp
      rw [this, hφ2]
      ring
    have hapos : 0 < a * φ := by positivity
    rw [eq_div_of_mul_eq hapos.ne' e, abs_div, abs_sub_comm, abs_of_pos hapos, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [inv_le_inv₀ hapos (by positivity)]
    nlinarith
  have hbound : ∀ n, |f^[n + 1] x - φ| ≤ |f^[1] x - φ| * φ⁻¹ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc |f^[n + 2] x - φ| ≤ |f^[n + 1] x - φ| * φ⁻¹ := hstep n
        _ ≤ |f^[1] x - φ| * φ⁻¹ ^ n * φ⁻¹ :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ = |f^[1] x - φ| * φ⁻¹ ^ (n + 1) := by ring
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  have hgeo : Tendsto (fun n : ℕ => |f^[1] x - φ| * φ⁻¹ ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := φ⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hφ1)).const_mul |f^[1] x - φ|
    simpa using this
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
    rw [Real.norm_eq_abs]; exact hbound n) hgeo
