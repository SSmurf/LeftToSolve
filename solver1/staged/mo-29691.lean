import OMAStatements.S_mo_29691

namespace P29691

open OMA.S_mo_29691 MeasureTheory

lemma quarter : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

lemma key (a : ENNReal) (ha : a ≤ 1) : a * (1 - a) ≤ ENNReal.ofReal (1 / 4) := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  obtain ⟨t, ht0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ a = ENNReal.ofReal t :=
    ⟨a.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hat).symm⟩
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ht0, ← ENNReal.ofReal_mul ht0]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (t - 1 / 2)]

lemma vol_hat (A : Set ℝ) (hA : MeasurableSet A) (hsub : A ⊆ Set.Icc (0:ℝ) 1) :
    volume (hatA A) = volume A * (1 - volume A) := by
  have e : hatA A = A ×ˢ (Set.Icc (0:ℝ) 1 \ A) := by
    ext ⟨x, y⟩
    show (x ∈ Set.Icc (0:ℝ) 1 ∧ y ∈ Set.Icc (0:ℝ) 1 ∧ x ∈ A ∧ y ∉ A) ↔
      (x ∈ A ∧ (y ∈ Set.Icc (0:ℝ) 1 ∧ y ∉ A))
    constructor
    · rintro ⟨-, hy, hxA, hyA⟩
      exact ⟨hxA, hy, hyA⟩
    · rintro ⟨hxA, hy, hyA⟩
      exact ⟨hsub hxA, hy, hxA, hyA⟩
  have hfin : volume A ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := volume (Set.Icc (0:ℝ) 1))
    · rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    · exact measure_mono hsub
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, measure_sdiff hsub hA.nullMeasurableSet hfin,
    Real.volume_Icc]
  simp

lemma vol_le (A : Set ℝ) (hsub : A ⊆ Set.Icc (0:ℝ) 1) : volume A ≤ 1 := by
  calc volume A ≤ volume (Set.Icc (0:ℝ) 1) := measure_mono hsub
    _ = 1 := by rw [Real.volume_Icc]; simp

end P29691

open P29691 MeasureTheory in
/-- For measurable `A` in `[0, 1]` the set is the product `A × ([0, 1] \ A)`, of measure
`a (1 - a)` with `a` the measure of `A`, which is at most `1 / 4`, with equality for
`A = [0, 1 / 2]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_29691.main := by
  unfold OMA.S_mo_29691.lambda1
  rw [quarter]
  apply le_antisymm
  · apply iSup_le; intro A
    apply iSup_le; intro hA
    apply iSup_le; intro hsub
    rw [vol_hat A hA hsub]
    exact key _ (vol_le A hsub)
  · have hA : MeasurableSet (Set.Icc (0:ℝ) (1 / 2)) := measurableSet_Icc
    have hsub : Set.Icc (0:ℝ) (1 / 2) ⊆ Set.Icc (0:ℝ) 1 :=
      Set.Icc_subset_Icc le_rfl (by norm_num)
    refine le_iSup_of_le (Set.Icc (0:ℝ) (1 / 2))
      (le_iSup_of_le hA (le_iSup_of_le hsub (le_of_eq ?_)))
    rw [vol_hat _ hA hsub, Real.volume_Icc, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (q := 1 / 2 - 0) (by norm_num),
      ← ENNReal.ofReal_mul (p := 1 / 2 - 0) (by norm_num)]
    congr 1
    norm_num
