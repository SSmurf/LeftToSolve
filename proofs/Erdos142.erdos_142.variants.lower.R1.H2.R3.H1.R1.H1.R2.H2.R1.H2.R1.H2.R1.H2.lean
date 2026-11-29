import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1
-- Credit: @SSmurf
-- Put N = b^m: log(b^m)^ε = (log b)^ε m^ε.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro k b C c ε hb hε h m hm
  have hN : 2 ≤ b ^ m := le_trans hb (Nat.le_self_pow (by omega) b)
  have key := h _ hN
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hlog : Real.log ((b ^ m : ℕ) : ℝ) ^ ε = Real.log (b : ℝ) ^ ε * (m : ℝ) ^ ε := by
    rw [Nat.cast_pow, Real.log_pow,
      Real.mul_rpow (Nat.cast_nonneg _) (Real.log_nonneg hb1), mul_comm]
  rw [hlog] at key
  calc (Erdos142.r k (b ^ m) : ℝ)
      ≤ C * ((b ^ m : ℕ) : ℝ) * Real.exp (-c * (Real.log (b : ℝ) ^ ε * (m : ℝ) ^ ε)) := key
    _ = C * ((b ^ m : ℕ) : ℝ) * Real.exp (-(c * Real.log (b : ℝ) ^ ε) * (m : ℝ) ^ ε) := by
        ring_nf
