import OMAStatements.S_mo_206427

namespace P206427

open OMA.S_mo_206427

lemma nd_ge (r v : ℕ) (hr : 2 ≤ r) (hv : ¬ r ∣ v) : 1 / (r : ℝ) ≤ nd (1 / (r : ℝ) * v) := by
  unfold nd
  set N := round (1 / (r : ℝ) * v) with hN
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr0' : (r : ℝ) ≠ 0 := ne_of_gt hr0
  have hne : (v : ℤ) - N * r ≠ 0 := by
    intro h
    apply hv
    have : (r : ℤ) ∣ (v : ℤ) := ⟨N, by linear_combination h⟩
    exact_mod_cast this
  have h1 : (1 : ℤ) ≤ |(v : ℤ) - N * r| := Int.one_le_abs hne
  have h2 : (1 : ℝ) ≤ |(v : ℝ) - N * r| := by exact_mod_cast h1
  have e : 1 / (r : ℝ) * v - N = ((v : ℝ) - N * r) / r := by field_simp
  rw [e, abs_div, abs_of_pos hr0]
  exact div_le_div_of_nonneg_right h2 hr0.le

end P206427

/-- If no speed is divisible by some `r` with `2 ≤ r ≤ k + 1`, then at time `1 / r` every
runner is at distance at least `1 / r ≥ 1 / (k + 1)` from the nearest integer, so the
restricted statement already implies the general one. -/
theorem OMA.solution : type_of% @OMA.S_mo_206427.main := by
  intro k hk
  constructor
  · intro H V hV
    by_cases hc : ∀ r ∈ Finset.Icc 2 (k + 1), ∃ v ∈ V, r ∣ v
    · exact H V hV hc
    · push Not at hc
      obtain ⟨r, hr, hrv⟩ := hc
      rw [Finset.mem_Icc] at hr
      have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      refine ⟨1 / (r : ℝ), ⟨by positivity, ?_⟩, fun v hv => ?_⟩
      · rw [div_le_one hr0]
        exact_mod_cast (by omega : 1 ≤ r)
      · calc 1 / ((k : ℝ) + 1) ≤ 1 / (r : ℝ) := by
              apply one_div_le_one_div_of_le hr0
              exact_mod_cast hr.2
          _ ≤ OMA.S_mo_206427.nd (1 / (r : ℝ) * v) := P206427.nd_ge r v hr.1 (hrv v hv)
  · intro H V hV _
    exact H V hV
