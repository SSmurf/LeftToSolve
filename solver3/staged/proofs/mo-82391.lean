import OMAStatements.S_mo_82391
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82391.main) := by
  intro h
  obtain ⟨g, hg, hfg⟩ := h (fun _ => 1) contDiffOn_const (by
    intro n x _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : iteratedDeriv n (fun _ : ℝ => (1 : ℝ)) x = 0 := by
        rw [iteratedDeriv_const]
        simp [Nat.pos_iff_ne_zero.mp hn]
      rw [this]; simp)
  have hlim : Tendsto (fun n : ℕ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-(((n:ℝ) + 1) * t)) * g t)
      atTop (𝓝 (∫ _ in Set.Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun t => |g t|) ?_ hg.abs ?_ ?_
    · intro n
      exact ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
        hg.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-(((n:ℝ) + 1) * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ ((n:ℝ) + 1) * t := mul_nonneg (by positivity) (le_of_lt ht)
        linarith
      exact mul_le_of_le_one_left (abs_nonneg _) h1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0:ℝ) < t := ht
      have h2 : Tendsto (fun n : ℕ => -(((n:ℝ) + 1) * t)) atTop atBot := by
        rw [tendsto_neg_atBot_iff]
        exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const ht'
      have h3 := (Real.tendsto_exp_atBot.comp h2).mul_const (g t)
      simpa using h3
  have heq : (fun n : ℕ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-(((n:ℝ) + 1) * t)) * g t)
      = fun _ => (1:ℝ) := by
    funext n
    exact (hfg ((n:ℝ) + 1) (by positivity)).symm
  rw [heq] at hlim
  have := tendsto_nhds_unique hlim tendsto_const_nhds
  simp at this
