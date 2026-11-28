import OMAStatements.S_oeis_a025184
import Mathlib

namespace TrinomialDiagonal

open PowerSeries OMA.S_oeis_a025184

/-- Approximants of the solution of `v = X * (1 + v ^ 2 + v ^ 4)`. -/
noncomputable def approx : ℕ → PowerSeries ℚ
  | 0 => 0
  | n + 1 => X * (1 + approx n ^ 2 + approx n ^ 4)

theorem approx_step (n : ℕ) : (X : PowerSeries ℚ) ^ n ∣ approx (n + 1) - approx n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * ((approx (n + 1) + approx n) * (1 + approx (n + 1) ^ 2 + approx n ^ 2)), ?_⟩
    have ha2 : approx (n + 1 + 1) = X * (1 + approx (n + 1) ^ 2 + approx (n + 1) ^ 4) := rfl
    have ha1 : approx (n + 1) = X * (1 + approx n ^ 2 + approx n ^ 4) := rfl
    rw [ha2]
    generalize approx (n + 1) = a1 at *
    generalize approx n = a at *
    linear_combination (X * ((a1 + a) * (1 + a1 ^ 2 + a ^ 2))) * hc - ha1

theorem approx_stab (m j : ℕ) : (X : PowerSeries ℚ) ^ m ∣ approx (m + j) - approx m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := (pow_dvd_pow (X : PowerSeries ℚ) (Nat.le_add_right m j)).trans (approx_step (m + j))
    have e : approx (m + (j + 1)) - approx m =
        (approx (m + j + 1) - approx (m + j)) + (approx (m + j) - approx m) := by
      rw [← add_assoc]; ring
    rw [e]
    exact dvd_add h ih

theorem exists_v : ∃ v : PowerSeries ℚ, v = X * (1 + v ^ 2 + v ^ 4) := by
  let v : PowerSeries ℚ := PowerSeries.mk (fun n => coeff n (approx (n + 1)))
  have hv : ∀ n, (X : PowerSeries ℚ) ^ n ∣ v - approx n := by
    intro n
    rw [X_pow_dvd_iff]
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + j := ⟨n - (m + 1), by omega⟩
    have h := approx_stab (m + 1) j
    rw [X_pow_dvd_iff] at h
    have h' := h m (Nat.lt_succ_self m)
    rw [map_sub] at h' ⊢
    rw [coeff_mk]
    linear_combination -h'
  refine ⟨v, ?_⟩
  ext n
  have h1 := hv (n + 1)
  have h2 := hv (n + 2)
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  have e : v - X * (1 + v ^ 2 + v ^ 4) = X ^ (n + 1) * (X * c2 - c1 * ((v + approx (n + 1)) *
      (1 + v ^ 2 + approx (n + 1) ^ 2)) * X) := by
    have ha : approx (n + 2) = X * (1 + approx (n + 1) ^ 2 + approx (n + 1) ^ 4) := rfl
    rw [ha] at hc2
    generalize approx (n + 1) = a1 at *
    linear_combination hc2 - (X * ((v + a1) * (1 + v ^ 2 + a1 ^ 2))) * hc1
  have h3 : coeff n (v - X * (1 + v ^ 2 + v ^ 4)) = 0 := by
    rw [e, coeff_X_pow_mul']
    simp
  rw [map_sub] at h3
  linear_combination h3

end TrinomialDiagonal
