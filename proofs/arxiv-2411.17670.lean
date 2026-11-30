import OMAStatements.S_arxiv_2411_17670

open OMA.S_arxiv_2411_17670

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17670.main := by
  intro I f g hI hf hg
  obtain ⟨hfc, hf⟩ := hf
  obtain ⟨hgc, hg⟩ := hg
  refine ⟨hfc.mul hgc, ?_⟩
  intro n x hx
  by_cases hsub : ∀ a ∈ I, ∀ b ∈ I, a = b
  · have hacc : ¬ AccPt x (Filter.principal I) := by
      rw [accPt_iff_nhds]
      intro h
      obtain ⟨y, hy, hne⟩ := h Set.univ Filter.univ_mem
      exact hne (hsub y hy.2 x hx)
    cases n with
    | zero =>
      have h1 := hf 0 x hx
      have h2 := hg 0 x hx
      simp only [pow_zero, one_mul, iteratedDerivWithin_zero] at h1 h2 ⊢
      exact mul_nonneg h1 h2
    | succ m =>
      rw [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hacc, mul_zero]
  · obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ I, ∃ b ∈ I, a ≠ b := by
      by_contra hc
      apply hsub
      intro a ha b hb
      by_contra hne
      exact hc ⟨a, ha, b, hb, hne⟩
    have hconv : Convex ℝ I := convex_iff_ordConnected.2 hI
    have hint : (interior I).Nonempty := by
      rcases lt_or_gt_of_ne hab with h | h
      · refine ⟨(a + b) / 2, ?_⟩
        have hsub' : Set.Ioo a b ⊆ interior I :=
          interior_maximal (Set.Ioo_subset_Icc_self.trans (hI.out ha hb)) isOpen_Ioo
        exact hsub' ⟨by linarith, by linarith⟩
      · refine ⟨(a + b) / 2, ?_⟩
        have hsub' : Set.Ioo b a ⊆ interior I :=
          interior_maximal (Set.Ioo_subset_Icc_self.trans (hI.out hb ha)) isOpen_Ioo
        exact hsub' ⟨by linarith, by linarith⟩
    have hU : UniqueDiffOn ℝ I := uniqueDiffOn_convex hconv hint
    have hfx : ContDiffWithinAt ℝ n f I x := (hfc x hx).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ n g I x := (hgc x hx).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul hx hU hfx hgx
    have e : (fun x => f x * g x) = f * g := rfl
    rw [e, hmul, Finset.mul_sum]
    apply Finset.sum_nonneg
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e2 : (-1 : ℝ) ^ n = (-1) ^ i * (-1) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi']
    have h1 := hf i x hx
    have h2 := hg (n - i) x hx
    have e3 : (-1 : ℝ) ^ n * ((n.choose i : ℝ) * iteratedDerivWithin i f I x *
        iteratedDerivWithin (n - i) g I x) =
        (n.choose i : ℝ) * (((-1) ^ i * iteratedDerivWithin i f I x) *
          ((-1) ^ (n - i) * iteratedDerivWithin (n - i) g I x)) := by
      rw [e2]
      ring
    rw [e3]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h1 h2)
