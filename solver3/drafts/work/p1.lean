import OMAStatements.S_oeis_a026765
import Mathlib

namespace KimberlingA026765

open PowerSeries
open OMA.S_oeis_a026765

/-- The Catalan series over the rationals. -/
noncomputable def cat : PowerSeries ℚ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

theorem cat_eq : cat = 1 + X * cat ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  unfold cat
  linear_combination -h

/-- A solution of `g = 1 + w g ^ 2` for every series `w` without constant term. -/
theorem exists_quad (w : PowerSeries ℚ) (hw : constantCoeff w = 0) :
    ∃ g : PowerSeries ℚ, g = 1 + w * g ^ 2 := by
  have ha : HasSubst w := HasSubst.of_constantCoeff_zero' hw
  have h := congrArg (PowerSeries.subst w) cat_eq
  have h1 : (1 : PowerSeries ℚ).subst w = 1 := by
    rw [← coe_substAlgHom ha, map_one]
  rw [subst_add ha, subst_mul ha, subst_pow ha, subst_X ha, h1] at h
  exact ⟨_, h⟩

/-- The algebraic series used to describe the columns of the triangle. -/
theorem exists_series : ∃ c A B E D : PowerSeries ℚ,
    c = 1 + X ^ 2 * c ^ 2 ∧ A = 1 + X ^ 2 * A + X ^ 2 * A * B ∧ B = 1 + X ^ 2 * A * B ∧
    B = (1 - X ^ 2) * A ∧ E * (1 - X ^ 2 * A - X ^ 2 * c) = 1 ∧
    D * (1 - X ^ 2 * A * B) = 1 := by
  obtain ⟨c, hc⟩ := exists_quad (X ^ 2) (by simp)
  set I : PowerSeries ℚ := (1 - X ^ 2)⁻¹ with hI
  have hI1 : (1 - X ^ 2) * I = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  obtain ⟨a, ha⟩ := exists_quad (X ^ 2 * I) (by simp)
  have hc0 : constantCoeff c = 1 := by
    have := congrArg constantCoeff hc
    simpa using this
  have ha0 : constantCoeff a = 1 := by
    have := congrArg constantCoeff ha
    simpa using this
  have hI0 : constantCoeff I = 1 := by
    have := congrArg constantCoeff hI1
    simpa using this
  refine ⟨c, a * I, a, (1 - X ^ 2 * (a * I) - X ^ 2 * c)⁻¹, (1 - X ^ 2 * (a * I) * a)⁻¹,
    hc, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination ha + a * hI1
  · linear_combination ha
  · linear_combination (-a) * hI1
  · exact PowerSeries.inv_mul_cancel _ (by simp)
  · exact PowerSeries.inv_mul_cancel _ (by simp)

/-- The algebraic identity behind the generating function. -/
theorem key_algebra (c A B E D : PowerSeries ℚ)
    (hc : c = 1 + X ^ 2 * c ^ 2) (hB : B = 1 + X ^ 2 * A * B)
    (hBA : B = (1 - X ^ 2) * A) (hE : E * (1 - X ^ 2 * A - X ^ 2 * c) = 1)
    (hD : D * (1 - X ^ 2 * A * B) = 1) :
    (1 - 5 * X ^ 2) * (1 + 2 * X ^ 3 * (E * X * A * D)) ^ 2 =
      (1 - 4 * X ^ 2) * (1 - X ^ 2) := by
  set q : PowerSeries ℚ := X ^ 2 with hq
  set s1 : PowerSeries ℚ := 1 - 2 * q * c with hs1d
  set s2 : PowerSeries ℚ := (1 - q) * (1 - 2 * q * A) with hs2d
  set W : PowerSeries ℚ := 1 + 2 * X ^ 3 * (E * X * A * D) with hWd
  have hR2 : (1 - q) * A = 1 + q * (1 - q) * A ^ 2 := by
    linear_combination hB - (1 - q * A) * hBA
  have hs1 : s1 ^ 2 = 1 - 4 * q := by linear_combination (-4 * q) * hc
  have hs2 : s2 ^ 2 = (1 - q) * (1 - 5 * q) := by
    linear_combination (-4 * q * (1 - q)) * hR2
  have hL1 : E * (s1 * (1 - q) + s2) = 2 * (1 - q) := by
    linear_combination 2 * (1 - q) * hE
  have hL2 : A * D * s2 = 1 := by
    linear_combination hD + D * hB - D * (1 - 2 * q * A) * hBA
  have hWs : W * s2 = s2 + 2 * q ^ 2 * E := by
    linear_combination 2 * q ^ 2 * E * hL2
  have hne : (2 * (1 - q) : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hq, map_ofNat] at this
  have hne1 : ((1 - q) : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hq] at this
  have hK : (2 * (1 - q)) * (s2 + 2 * q ^ 2 * E) = (2 * (1 - q)) * (s1 * (1 - q)) := by
    linear_combination E * hs2 - E * (1 - q) ^ 2 * hs1 - (s2 - s1 * (1 - q)) * hL1
  have hK' : W * s2 = s1 * (1 - q) := by
    rw [hWs]; exact mul_left_cancel₀ hne hK
  apply mul_left_cancel₀ hne1
  calc (1 - q) * ((1 - 5 * q) * W ^ 2) = (W * s2) ^ 2 := by
        linear_combination (-(W ^ 2)) * hs2
    _ = (s1 * (1 - q)) ^ 2 := by rw [hK']
    _ = (1 - q) * ((1 - 4 * q) * (1 - q)) := by linear_combination (1 - q) ^ 2 * hs1

end KimberlingA026765
