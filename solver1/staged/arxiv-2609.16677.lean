import OMAStatements.S_arxiv_2609_16677

open OMA.S_arxiv_2609_16677

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_16677.main := by
  intro m Φ hΦ
  have hsecond : ∀ x y : ℝ, 0 < y →
      deriv (fun v => -x * v / v ^ m) y = -x * ((1 - m) * y ^ (-m)) := by
    intro x y hy
    have heq : (fun v : ℝ => -x * v / v ^ m) =ᶠ[nhds y] (fun v => -x * v ^ (1 - m)) := by
      filter_upwards [Ioi_mem_nhds hy] with v hv
      rw [Real.rpow_sub hv, Real.rpow_one]
      ring
    rw [heq.deriv_eq,
      ((Real.hasDerivAt_rpow_const (p := 1 - m) (Or.inl hy.ne')).const_mul (-x)).deriv,
      show (1 - m - 1 : ℝ) = -m by ring]
  have hwd : ∀ x y : ℝ, 0 < y → weightedDivergence m Φ x y =
      (deriv (fun u => Φ u y) x - (1 - m) * x) / y ^ m := by
    intro x y hy
    unfold weightedDivergence
    have hpos : 0 < y ^ m := Real.rpow_pos_of_pos hy m
    rw [deriv_div_const, hsecond x y hy, Real.rpow_neg hy.le]
    field_simp
    ring
  have hq : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (1 - m) / 2 * u ^ 2) ((1 - m) * u) u := by
    intro u
    have := (hasDerivAt_pow 2 u).const_mul ((1 - m) / 2)
    norm_num at this
    exact this.congr_deriv (by ring)
  refine ⟨⟨fun h => ?_, fun ⟨ψ, hψ⟩ x y hy => ?_⟩, ?_⟩
  · refine ⟨fun y => Φ 0 y, fun x y hy => ?_⟩
    have hd : ∀ u, deriv (fun u => Φ u y) u = (1 - m) * u := by
      intro u
      have := h u y hy
      rw [hwd u y hy, div_eq_zero_iff] at this
      rcases this with h1 | h1
      · linarith
      · exact absurd h1 (Real.rpow_pos_of_pos hy m).ne'
    have hdiff : Differentiable ℝ (fun u => Φ u y - (1 - m) / 2 * u ^ 2) :=
      fun u => ((hΦ y hy) u).sub (hq u).differentiableAt
    have hconst := is_const_of_deriv_eq_zero hdiff (fun u => by
      have hd2 : HasDerivAt (fun u => Φ u y - (1 - m) / 2 * u ^ 2)
          (deriv (fun u => Φ u y) u - (1 - m) * u) u :=
        ((hΦ y hy) u).hasDerivAt.sub (hq u)
      rw [hd2.deriv, hd u, sub_self])
    have := hconst x 0
    show Φ x y = (1 - m) / 2 * x ^ 2 + Φ 0 y
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] at this
    linarith
  · rw [hwd x y hy]
    have hfun : (fun u => Φ u y) = fun u => (1 - m) / 2 * u ^ 2 + ψ y :=
      funext fun u => hψ u y hy
    rw [hfun, ((hq x).add_const (ψ y)).deriv, sub_self, zero_div]
  · intro ψ hψ x y hy
    dsimp only
    have hpos : 0 < y ^ m := Real.rpow_pos_of_pos hy m
    have hf : ContinuousOn (fun s : ℝ => ψ s * s ^ (-m)) (Set.Ioi 0) :=
      hψ.mul (fun s hs => (Real.continuousAt_rpow_const s (-m)
        (Or.inl (Set.mem_Ioi.1 hs).ne')).continuousWithinAt)
    have hint : IntervalIntegrable (fun s : ℝ => ψ s * s ^ (-m)) MeasureTheory.volume 1 y := by
      apply ContinuousOn.intervalIntegrable
      apply hf.mono
      intro s hs
      rw [Set.mem_uIcc] at hs
      simp only [Set.mem_Ioi]
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hFTC := intervalIntegral.integral_hasDerivAt_right hint
      (hf.stronglyMeasurableAtFilter isOpen_Ioi y hy) (hf.continuousAt (Ioi_mem_nhds hy))
    constructor
    · have h2 := (((hasDerivAt_pow 2 x).div_const 2).mul_const (y ^ (1 - m))).add_const
        (∫ s in (1:ℝ)..y, ψ s * s ^ (-m))
      refine h2.congr_deriv ?_
      rw [Real.rpow_sub hy, Real.rpow_one]
      norm_num
      try ring
    · have h2 := ((Real.hasDerivAt_rpow_const (p := 1 - m) (Or.inl hy.ne')).const_mul
        (x ^ 2 / 2)).add hFTC
      refine h2.congr_deriv ?_
      rw [show (1 - m - 1 : ℝ) = -m by ring, Real.rpow_neg hy.le]
      field_simp
      try ring
