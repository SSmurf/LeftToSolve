import OMAStatements.S_oeis_a057030

-- Problem: A057030
-- Upstream: formal-conjectures statements/oeis-a057030.lean:0 (declaration OMA.S_oeis_a057030.main)
-- Credit: @SSmurf

namespace OMA.S_oeis_a057030

lemma sourcePosition_shift (m f i : ℕ) :
    sourcePosition m (f + 1) (i + 1) = sourcePosition m f i + 1 := by
  unfold sourcePosition
  by_cases h : i < f
  · have h' : i + 1 < f + 1 := by omega
    simp [h, h']
  · have h' : ¬ (i + 1 < f + 1) := by omega
    have e : i + 1 - (f + 1) = i - f := by omega
    simp only [h, h', if_false, e]
    omega

lemma afterStages_shift (r : ℕ) : ∀ i : ℕ,
    afterStages 1 r (i + 1) = afterStages 0 r i + 1 := by
  induction r with
  | zero => intro i; simp [afterStages]
  | succ r ih =>
    intro i
    simp only [afterStages]
    have := sourcePosition_shift (r + 2) (r + 1) i
    simp only [Nat.add_zero] at *
    rw [this, ih]

end OMA.S_oeis_a057030

open OMA.S_oeis_a057030 in
theorem OMA.solution : type_of% @OMA.S_oeis_a057030.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold term
  have h1 : m + 1 + 1 - 1 = m + 1 := by omega
  have h2 : m + 1 - 1 = m := by omega
  rw [h1, h2, afterStages_shift]
  have h3 : afterStages 0 (m + 1 + 1) m = afterStages 0 (m + 1) m := by
    conv_lhs => rw [afterStages]
    have : sourcePosition (m + 1 + 2) (m + 1 + 1 + 0) m = m := by
      unfold sourcePosition
      have : m < m + 1 + 1 + 0 := by omega
      simp [this]
    rw [this]
  rw [h3]
  omega
