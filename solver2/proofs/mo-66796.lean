import OMAStatements.S_mo_66796
import Mathlib

namespace OMA.Aux66796

theorem tri (a b c d : ℝ) : |a + b + c - d| ≤ |a| + |b| + |c| + |d| := by
  rw [abs_le]
  constructor <;>
    linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b, neg_abs_le c,
      le_abs_self c, neg_abs_le d, le_abs_self d]

end OMA.Aux66796

open OMA.Aux66796 in
theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ h1 h2 hq1 hqQ h3 h4
  by_contra hlt
  push_neg at hlt
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hu
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hβ' : 0 < |β| := abs_pos.2 hβ
  have hXlt : |(u : ℝ) * (α / β) + v + γ / β| * Q ^ 2 < 1 := by
    have e : (u : ℝ) * (α / β) + v + γ / β = ((u : ℝ) * α + v * β + γ) / β := by field_simp
    rw [e, abs_div, div_mul_eq_mul_div, div_lt_one hβ']
    have := (lt_div_iff₀ hQ2).1 hlt
    linarith
  have hE1lt : |θ₁ - α / β| * Q ^ 2 < 1 / 100 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 100 * Q ^ 2)).1 h1
    linarith
  have hE2lt : |θ₂ - γ / β| * Q ^ 2 < 1 := (lt_div_iff₀ hQ2).1 h2
  have hE3lt : |θ₁ - (p : ℝ) / q| * (q : ℝ) ^ 2 < 1 := (lt_div_iff₀ (by positivity)).1 h3
  have hround := round_le ((q : ℝ) * θ₂) (-(u * p + q * v) : ℤ)
  have ident : (q : ℝ) * θ₂ - ((-(u * p + q * v) : ℤ) : ℝ)
      = q * ((u : ℝ) * (α / β) + v + γ / β) + q * u * (θ₁ - α / β) + q * (θ₂ - γ / β)
        - u * (q * (θ₁ - (p : ℝ) / q)) := by
    push_cast; field_simp; ring
  have hN : |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)|
      ≤ q * |(u : ℝ) * (α / β) + v + γ / β| + q * |(u : ℝ)| * |θ₁ - α / β|
        + q * |θ₂ - γ / β| + |(u : ℝ)| * (q * |θ₁ - (p : ℝ) / q|) := by
    refine hround.trans ?_
    rw [ident]
    refine (tri _ _ _ _).trans (le_of_eq ?_)
    simp only [abs_mul, abs_of_pos hq0]
  have hfin : 1.01 * A + 2 ≤ q * (q * |(u : ℝ) * (α / β) + v + γ / β|
      + q * |(u : ℝ)| * |θ₁ - α / β| + q * |θ₂ - γ / β|
      + |(u : ℝ)| * (q * |θ₁ - (p : ℝ) / q|)) :=
    le_trans h4 (mul_le_mul_of_nonneg_left hN hq0.le)
  have hq2 : (q : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hq0.le hqQ 2
  have b1 : (q : ℝ) ^ 2 * |(u : ℝ) * (α / β) + v + γ / β|
      ≤ Q ^ 2 * |(u : ℝ) * (α / β) + v + γ / β| :=
    mul_le_mul_of_nonneg_right hq2 (abs_nonneg _)
  have b2 : (q : ℝ) ^ 2 * |θ₂ - γ / β| ≤ Q ^ 2 * |θ₂ - γ / β| :=
    mul_le_mul_of_nonneg_right hq2 (abs_nonneg _)
  have b3 : (q : ℝ) ^ 2 * |(u : ℝ)| * |θ₁ - α / β| ≤ A * (|θ₁ - α / β| * Q ^ 2) := by
    have h5 : (q : ℝ) ^ 2 * |(u : ℝ)| ≤ Q ^ 2 * A := mul_le_mul hq2 hu (abs_nonneg _) hQ2.le
    calc (q : ℝ) ^ 2 * |(u : ℝ)| * |θ₁ - α / β| ≤ Q ^ 2 * A * |θ₁ - α / β| :=
          mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
      _ = A * (|θ₁ - α / β| * Q ^ 2) := by ring
  have b3' : A * (|θ₁ - α / β| * Q ^ 2) ≤ A * (1 / 100) :=
    mul_le_mul_of_nonneg_left hE1lt.le hA
  have b4 : |(u : ℝ)| * (|θ₁ - (p : ℝ) / q| * (q : ℝ) ^ 2) ≤ A * 1 :=
    mul_le_mul hu hE3lt.le (by positivity) hA
  have expand : (q : ℝ) * (q * |(u : ℝ) * (α / β) + v + γ / β|
      + q * |(u : ℝ)| * |θ₁ - α / β| + q * |θ₂ - γ / β|
      + |(u : ℝ)| * (q * |θ₁ - (p : ℝ) / q|))
      = (q : ℝ) ^ 2 * |(u : ℝ) * (α / β) + v + γ / β|
        + (q : ℝ) ^ 2 * |(u : ℝ)| * |θ₁ - α / β| + (q : ℝ) ^ 2 * |θ₂ - γ / β|
        + |(u : ℝ)| * (|θ₁ - (p : ℝ) / q| * (q : ℝ) ^ 2) := by ring
  rw [expand] at hfin
  linarith
