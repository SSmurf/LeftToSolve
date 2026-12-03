import OMAStatements.S_mo_395813
import Mathlib

namespace OMA.S_mo_395813.Proof

theorem nested {X : Type*} [PseudoMetricSpace X] [ProperSpace X] (c : ℕ → X) (r : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n)
    (h : ∀ n, Metric.closedBall (c (n + 1)) (r (n + 1)) ⊆ Metric.closedBall (c n) (r n)) :
    (⋂ n, Metric.closedBall (c n) (r n)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ h
    (fun n => Metric.nonempty_closedBall.2 (hr n)) (isCompact_closedBall _ _)
    (fun _ => Metric.isClosed_closedBall)

end OMA.S_mo_395813.Proof

open OMA.S_mo_395813.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_395813.main := by
  refine ⟨fun c r hr h => nested c r hr h, fun c r hr h => nested c r hr h, ?_⟩
  intro hall
  have hex : ∀ n : ℕ, ∃ q : ℚ, Real.sqrt 2 < q ∧ (q:ℝ) < Real.sqrt 2 + (1 / 4 : ℝ) ^ n := fun n =>
    exists_rat_btwn (by
      have : (0:ℝ) < (1 / 4) ^ n := by positivity
      linarith)
  choose c hc1 hc2 using hex
  have h42 : ∀ n : ℕ, (1 / 4 : ℝ) ^ n ≤ (1 / 2) ^ n := fun n =>
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  obtain ⟨q, hq⟩ := hall c (fun n => 3 * (1 / 2) ^ n) (fun n => by positivity) (by
    intro n x hx
    rw [Metric.mem_closedBall, Rat.dist_eq] at hx ⊢
    have h1 := hc1 n
    have h2 := hc2 n
    have h3 := hc1 (n + 1)
    have h4 := hc2 (n + 1)
    have h8 : (0:ℝ) < (1 / 4) ^ n := by positivity
    have h9 : (0:ℝ) < (1 / 2) ^ n := by positivity
    have h5 : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4) ^ n := by
      rw [pow_succ]
      linarith
    have h6 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by
      rw [pow_succ]
      ring
    have h7 := h42 n
    rw [abs_le] at hx ⊢
    rw [h6] at hx
    constructor <;> linarith [hx.1, hx.2])
  rw [Set.mem_iInter] at hq
  have hne : (q:ℝ) ≠ Real.sqrt 2 := (irrational_sqrt_two.ne_rat q).symm
  have hd : 0 < |(q:ℝ) - Real.sqrt 2| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < |(q:ℝ) - Real.sqrt 2| / 4 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  have h1 := hq n
  rw [Metric.mem_closedBall, Rat.dist_eq, abs_le] at h1
  have h2 := hc1 n
  have h3 := hc2 n
  have h4 := h42 n
  have h5 : |(q:ℝ) - Real.sqrt 2| ≤ 4 * (1 / 2) ^ n := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  linarith
