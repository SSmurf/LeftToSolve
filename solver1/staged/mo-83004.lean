import OMAStatements.S_mo_83004

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e hx hy he
  constructor
  · intro hxy
    have hd : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
    have hev : ∀ᶠ n in atTop, (e n : ℝ) < |x - y| / 4 :=
      he.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with n hn
    obtain ⟨h1, h1'⟩ := abs_le.1 (hx n)
    obtain ⟨h2, h2'⟩ := abs_le.1 (hy n)
    have key : (2:ℝ) * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by
      rcases lt_abs.1 (show 4 * (e n : ℝ) < |x - y| by linarith) with h | h
      · exact lt_abs.2 (Or.inl (by linarith))
      · exact lt_abs.2 (Or.inr (by linarith))
    exact_mod_cast key
  · intro hev hxy
    subst hxy
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨h1, h1'⟩ := abs_le.1 (hx n)
    obtain ⟨h2, h2'⟩ := abs_le.1 (hy n)
    have key : |(a n : ℝ) - (b n : ℝ)| ≤ (2:ℝ) * (e n : ℝ) :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have : |a n - b n| ≤ 2 * e n := by exact_mod_cast key
    linarith
