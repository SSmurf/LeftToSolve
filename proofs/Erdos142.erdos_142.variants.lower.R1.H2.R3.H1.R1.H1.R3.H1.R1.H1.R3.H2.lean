import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1.R3
-- Credit: @SSmurf
-- Absorption of small N: r k N is at most N, and below the threshold the factor
-- exp(c log(N)^ε) is bounded, so a larger constant covers every N at least 2.

namespace OMA.SS522b45

open Filter Real

theorem r_le (k N : ℕ) : Erdos142.r k N ≤ N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, _, rfl⟩
  exact (Finset.card_mono hS).trans_eq (by simp)

theorem absorb_aux (f : ℕ → ℕ) (hfN : ∀ N, f N ≤ N) (C c ε : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hε : 0 < ε)
    (h : ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ N : ℕ, 2 ≤ N →
      (f N : ℝ) ≤ C' * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h
  set B : ℝ := exp (c * log ((N₀ : ℝ) + 2) ^ ε) with hB
  refine ⟨max C B, lt_max_of_lt_left hC, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hE : 0 < exp (-c * log (N : ℝ) ^ ε) := exp_pos _
  by_cases hbig : N₀ ≤ N
  · calc (f N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := hN₀ N hbig
      _ ≤ max C B * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hNpos.le
  · push Not at hbig
    have hfle : (f N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hfN N
    have hlog0 : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlogle : log (N : ℝ) ≤ log ((N₀ : ℝ) + 2) := by
      apply Real.log_le_log hNpos
      have : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hbig.le
      linarith
    have hpow : log (N : ℝ) ^ ε ≤ log ((N₀ : ℝ) + 2) ^ ε := Real.rpow_le_rpow hlog0 hlogle hε.le
    have hone : 1 ≤ B * exp (-c * log (N : ℝ) ^ ε) := by
      rw [hB, ← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    calc (f N : ℝ) ≤ (N : ℝ) := hfle
      _ ≤ (N : ℝ) * (B * exp (-c * log (N : ℝ) ^ ε)) := by
          nlinarith
      _ = B * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by ring
      _ ≤ max C B * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hNpos.le

end OMA.SS522b45

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3.H2 := by
  intro k C c ε hC hc hε h
  exact OMA.SS522b45.absorb_aux (Erdos142.r k) (OMA.SS522b45.r_le k) C c ε hC hc hε h
