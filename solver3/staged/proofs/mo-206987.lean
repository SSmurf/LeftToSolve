import OMAStatements.S_mo_206987
import Mathlib

open OMA.S_mo_206987 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_206987.main := by
  intro Ω _ μ _ θ θhat score h1 h2 h3 K hK hsc
  have hI : Integrable (fun ω => |θhat ω - θ| * K) μ := h1.abs.mul_const K
  have hle : ∫ ω, (θhat ω - θ) * score ω ∂μ ≤ ∫ ω, |θhat ω - θ| * K ∂μ := by
    refine integral_mono_ae h2 hI ?_
    filter_upwards [hsc] with ω hω
    calc (θhat ω - θ) * score ω ≤ |(θhat ω - θ) * score ω| := le_abs_self _
      _ = |θhat ω - θ| * |score ω| := abs_mul _ _
      _ ≤ |θhat ω - θ| * K := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  rw [h3, integral_mul_const] at hle
  rw [div_le_iff₀ hK]
  exact hle
