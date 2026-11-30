import OMAStatements.S_mo_444617
import Mathlib

namespace OMA.S_mo_444617.Proof

open OMA.S_mo_444617 Polynomial

lemma height_of (w : ℂ → ℝ) (p : ℂ[X]) (x y : ℝ) (n0 : ℕ) (h0 : p.coeff n0 ≠ 0)
    (hy : y = w (p.coeff n0) + n0 * x)
    (hall : ∀ n, p.coeff n ≠ 0 → w (p.coeff n) + n * x ≤ y) :
    Height w p x y :=
  ⟨⟨n0, h0, hy⟩, by rintro a ⟨n, hn, rfl⟩; exact hall n hn⟩

lemma cf (n : ℕ) : ((X : ℂ[X])^2).coeff n = if n = 2 then 1 else 0 := by
  rw [coeff_X_pow]

lemma cg (n : ℕ) : ((X : ℂ[X]) + X^2).coeff n
    = (if n = 1 then 1 else 0) + (if n = 2 then 1 else 0) := by
  rw [coeff_add, coeff_X_pow, coeff_X]
  simp [eq_comm]

lemma comp_eq : ((X : ℂ[X])^2).comp (X + X^2) = X^2 + C 2 * X^3 + X^4 := by
  rw [X_pow_comp]
  simp only [map_ofNat]
  ring

lemma ch (n : ℕ) : (((X : ℂ[X])^2).comp (X + X^2)).coeff n
    = (if n = 2 then 1 else 0) + (if n = 3 then 2 else 0) + (if n = 4 then 1 else 0) := by
  rw [comp_eq, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_C_mul, coeff_X_pow]
  simp

lemma failure (w : ℂ → ℝ) (h12 : w 1 + 2 * w 1 ≠ w 2) (hle : w 1 ≤ w 2) :
    Failure w (X^2) (X + X^2) := by
  refine ⟨w 1, w 1 + 2 * w 1, w 2, ?_, ?_, ?_, h12⟩
  · refine height_of w _ 0 (w 1) 1 (by rw [cg]; norm_num) (by rw [cg]; norm_num) ?_
    intro n hn
    rw [cg] at hn ⊢
    by_cases h1 : n = 1
    · subst h1; norm_num
    · by_cases h2 : n = 2
      · subst h2; norm_num
      · simp [h1, h2] at hn
  · refine height_of w _ (w 1) _ 2 (by rw [cf]; norm_num) (by rw [cf]; norm_num) ?_
    intro n hn
    rw [cf] at hn ⊢
    by_cases h2 : n = 2
    · subst h2; norm_num
    · simp [h2] at hn
  · refine height_of w _ 0 (w 2) 3 (by rw [ch]; norm_num) (by rw [ch]; norm_num) ?_
    intro n hn
    rw [ch] at hn ⊢
    by_cases h2 : n = 2
    · subst h2; norm_num; exact hle
    · by_cases h3 : n = 3
      · subst h3; norm_num
      · by_cases h4 : n = 4
        · subst h4; norm_num; exact hle
        · simp [h2, h3, h4] at hn

end OMA.S_mo_444617.Proof

open OMA.S_mo_444617 OMA.S_mo_444617.Proof Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_444617.main := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 : ‖(2:ℂ)‖ = 2 := by simp
  refine ⟨X^2, X + X^2, by simp, by simp, ?_, failure _ ?_ ?_, failure _ ?_ ?_⟩
  · intro p hp n hn
    rcases hp with rfl | rfl
    · rw [cf] at hn ⊢
      by_cases h2 : n = 2
      · subst h2; norm_num
      · simp [h2] at hn
    · rw [cg] at hn ⊢
      by_cases h1 : n = 1
      · subst h1; norm_num
      · by_cases h2 : n = 2
        · subst h2; norm_num
        · simp [h1, h2] at hn
  · show (1:ℂ).re + 2 * (1:ℂ).re ≠ (2:ℂ).re
    norm_num
  · show (1:ℂ).re ≤ (2:ℂ).re
    norm_num
  · show Real.log ‖(1:ℂ)‖ + 2 * Real.log ‖(1:ℂ)‖ ≠ Real.log ‖(2:ℂ)‖
    rw [norm_one, Real.log_one, hn2]
    intro h; linarith
  · show Real.log ‖(1:ℂ)‖ ≤ Real.log ‖(2:ℂ)‖
    rw [norm_one, Real.log_one, hn2]
    exact hlog.le
