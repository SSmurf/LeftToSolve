import OMAStatements.S_mo_449721

open OMA.S_mo_449721

theorem OMA.solution : type_of% @OMA.S_mo_449721.main := by
  intro α hα _ d j _ _
  have hloc : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, holderLoc α g ≤ holder α g := by
    intro g
    unfold holderLoc holder
    refine iSup₂_mono fun x y => ?_
    exact iSup_mono fun _ => iSup_le fun _ => le_rfl
  have hhol : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      holder α g ≤ holderLoc α g + 2 * supNorm g := by
    intro g
    unfold holder
    refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
    by_cases h1 : dist x y ≤ 1
    · refine le_add_right ?_
      unfold holderLoc
      exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hxy (le_iSup_of_le h1 le_rfl)))
    · refine le_add_left ?_
      have h1' : 1 ≤ dist x y := (lt_of_not_ge h1).le
      have hp : 1 ≤ dist x y ^ α := Real.one_le_rpow h1' hα.le
      have hx : ENNReal.ofReal |g x| ≤ supNorm g := le_iSup (fun z => ENNReal.ofReal |g z|) x
      have hy : ENNReal.ofReal |g y| ≤ supNorm g := le_iSup (fun z => ENNReal.ofReal |g z|) y
      calc ENNReal.ofReal (|g x - g y| / dist x y ^ α) ≤ ENNReal.ofReal (|g x| + |g y|) := by
            apply ENNReal.ofReal_le_ofReal
            calc |g x - g y| / dist x y ^ α ≤ |g x - g y| := div_le_self (abs_nonneg _) hp
              _ ≤ |g x| + |g y| := abs_sub _ _
        _ = ENNReal.ofReal |g x| + ENNReal.ofReal |g y| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ supNorm g + supNorm g := add_le_add hx hy
        _ = 2 * supNorm g := (two_mul _).symm
  refine ⟨3, by norm_num, fun f _ => ?_⟩
  unfold normH normC
  constructor
  · gcongr with k hk
    exact hloc _
  · set A := ∑ k ∈ idxLe d j, supNorm (D k f) with hA
    set B := ∑ k ∈ idxEq d j, holderLoc α (D k f) with hBdef
    have hB : ∑ k ∈ idxEq d j, holder α (D k f) ≤
        B + 2 * ∑ k ∈ idxEq d j, supNorm (D k f) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => hhol _
    have hE : ∑ k ∈ idxEq d j, supNorm (D k f) ≤ A := by
      apply Finset.sum_le_sum_of_subset
      intro k hk
      simp only [idxEq, idxLe, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.le⟩
    calc A + ∑ k ∈ idxEq d j, holder α (D k f) ≤ A + (B + 2 * A) :=
          add_le_add le_rfl (hB.trans (by gcongr))
      _ = 3 * A + B := by ring
      _ ≤ 3 * A + 3 * B := add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))
      _ = 3 * (A + B) := by ring
