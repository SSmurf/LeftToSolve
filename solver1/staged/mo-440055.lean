import OMAStatements.S_mo_440055

namespace P440055

open Filter Topology

/-- The orbit `x n = fract (2 ^ n * √2)` of the doubling map. -/
noncomputable def x (n : ℕ) : ℝ := Int.fract ((2 : ℝ) ^ n * Real.sqrt 2)

theorem x_nonneg (n : ℕ) : 0 ≤ x n := Int.fract_nonneg _

theorem x_lt_one (n : ℕ) : x n < 1 := Int.fract_lt_one _

theorem x_ne_zero (n : ℕ) : x n ≠ 0 := by
  intro h
  have hirr : Irrational ((2 : ℝ) ^ n * Real.sqrt 2) := by
    have := irrational_sqrt_two.natCast_mul (m := 2 ^ n) (by positivity)
    simpa using this
  rw [x, Int.fract_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  exact hirr.ne_int m hm.symm

theorem x_succ (n : ℕ) : x (n + 1) = 2 * x n - ⌊2 * x n⌋ := by
  have h : (2 : ℝ) ^ (n + 1) * Real.sqrt 2 =
      2 * x n + ((2 * ⌊(2 : ℝ) ^ n * Real.sqrt 2⌋ : ℤ) : ℝ) := by
    rw [x, ← Int.self_sub_floor]
    push_cast
    ring
  rw [x, h, Int.fract_add_intCast, ← Int.self_sub_floor]

/-- The orbit does not converge: near a limit the doubling map would have to fix the
limit, which forces the distance to `0` or to `1` to double at every step. -/
theorem not_tendsto (a : ℝ) : ¬ Tendsto x atTop (𝓝 a) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (1 / 8) (by norm_num)
  have hb : ∀ n ≥ N, a - 1 / 8 < x n ∧ x n < a + 1 / 8 := by
    intro n hn
    have := hN n hn
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  have hstep : ∀ n ≥ N, (x n < 1 / 4 ∧ x (n + 1) = 2 * x n) ∨
      (3 / 4 < x n ∧ x (n + 1) = 2 * x n - 1) := by
    intro n hn
    have h1 := hb n hn
    have h2 := hb (n + 1) (by omega)
    have e := x_succ n
    have h0 : 0 ≤ ⌊2 * x n⌋ := Int.floor_nonneg.2 (by linarith [x_nonneg n])
    have h1' : ⌊2 * x n⌋ < 2 := Int.floor_lt.2 (by push_cast; linarith [x_lt_one n])
    have hfl : ⌊2 * x n⌋ = 0 ∨ ⌊2 * x n⌋ = 1 := by omega
    rcases hfl with hk | hk
    · rw [hk] at e
      push_cast at e
      left
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [hk] at e
      push_cast at e
      right
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hpos : 0 < x N := lt_of_le_of_ne (x_nonneg N) (Ne.symm (x_ne_zero N))
  have hNb := hb N le_rfl
  rcases hstep N le_rfl with ⟨hlow, -⟩ | ⟨hhigh, -⟩
  · have hpow : ∀ j, x (N + j) = 2 ^ j * x N := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hj := hb (N + j) (by omega)
        rcases hstep (N + j) (by omega) with ⟨-, e⟩ | ⟨h34, -⟩
        · rw [← add_assoc, e, ih]
          ring
        · exfalso
          linarith [hj.1, hj.2, hNb.1, hNb.2]
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / x N) (by norm_num : (1 : ℝ) < 2)
    have h1 := x_lt_one (N + j)
    rw [hpow j] at h1
    rw [div_lt_iff₀ hpos] at hj
    linarith
  · have hpow : ∀ j, 1 - x (N + j) = 2 ^ j * (1 - x N) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hj := hb (N + j) (by omega)
        rcases hstep (N + j) (by omega) with ⟨h14, -⟩ | ⟨-, e⟩
        · exfalso
          linarith [hj.1, hj.2, hNb.1, hNb.2]
        · rw [← add_assoc, e]
          linear_combination 2 * ih
    have hq : 0 < 1 - x N := by linarith [x_lt_one N]
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / (1 - x N)) (by norm_num : (1 : ℝ) < 2)
    have h1 := x_nonneg (N + j)
    rw [div_lt_iff₀ hq] at hj
    have := hpow j
    linarith

end P440055

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_440055.main := by
  show ∃ a b : ℝ, a ≠ b ∧ MapClusterPt a atTop P440055.x ∧ MapClusterPt b atTop P440055.x
  by_contra hcon
  push Not at hcon
  have hmem : ∀ᶠ n in atTop, P440055.x n ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun n => ⟨P440055.x_nonneg n, (P440055.x_lt_one n).le⟩
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hmem.frequently
  apply P440055.not_tendsto a
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem fun b _ hb => ?_
  by_contra hne
  exact hcon a b (Ne.symm hne) ha hb
