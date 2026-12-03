import OMAStatements.S_arxiv_2112_01976
import Mathlib

namespace OMA.S_arxiv_2112_01976.Proof

open Set

theorem core (G : ℝ → ℝ) (τ r : ℝ) (h : ℝ → ℝ) (hr : r ≤ 0) (hτ : 0 < τ)
    (hd : ∀ t, 0 < t → HasDerivAt G (t ^ r * h t) t)
    (hanti : StrictAntiOn h (Ioi 0)) (h0 : h τ = 0) :
    IsMaxOn G (Ioi 0) τ ∧ StrictMonoOn G (Ioo 0 τ) ∧ ConcaveOn ℝ (Ioo 0 τ) G := by
  have hcont : ∀ s : Set ℝ, s ⊆ Ioi 0 → ContinuousOn G s := fun s hs x hx =>
    (hd x (hs hx)).continuousAt.continuousWithinAt
  have hdiff : ∀ s : Set ℝ, s ⊆ Ioi 0 → DifferentiableOn ℝ G s := fun s hs x hx =>
    (hd x (hs hx)).differentiableAt.differentiableWithinAt
  have hder : ∀ t, 0 < t → deriv G t = t ^ r * h t := fun t ht => (hd t ht).deriv
  have hpos : ∀ t, 0 < t → t < τ → 0 < h t := fun t ht htτ => by
    have := hanti (mem_Ioi.2 ht) (mem_Ioi.2 hτ) htτ
    rwa [h0] at this
  have hneg : ∀ t, τ < t → h t < 0 := fun t htτ => by
    have := hanti (mem_Ioi.2 hτ) (mem_Ioi.2 (hτ.trans htτ)) htτ
    rwa [h0] at this
  have hmono : StrictMonoOn G (Ioc 0 τ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 τ) (hcont _ fun x hx => hx.1) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [hder x hx.1]
    exact mul_pos (Real.rpow_pos_of_pos hx.1 r) (hpos x hx.1 hx.2)
  have hantiG : AntitoneOn G (Ici τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici τ) (hcont _ fun x hx => hτ.trans_le hx)
      (hdiff _ fun x hx => ?_) ?_
    · rw [interior_Ici] at hx
      exact hτ.trans hx
    · intro x hx
      rw [interior_Ici] at hx
      rw [hder x (hτ.trans hx)]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos (hτ.trans hx) r).le
        (hneg x hx).le
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases le_total t τ with h1 | h1
    · exact hmono.monotoneOn ⟨ht, h1⟩ ⟨hτ, le_rfl⟩ h1
    · exact hantiG (mem_Ici.2 le_rfl) (mem_Ici.2 h1) h1
  · exact hmono.mono Ioo_subset_Ioc_self
  · refine AntitoneOn.concaveOn_of_deriv (convex_Ioo 0 τ) (hcont _ fun x hx => hx.1)
      (hdiff _ fun x hx => ?_) ?_
    · rw [interior_Ioo] at hx
      exact hx.1
    · rw [interior_Ioo]
      intro x hx y hy hxy
      rw [hder x hx.1, hder y hy.1]
      refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hx.1 hxy hr) ?_ (hpos y hy.1 hy.2).le
        (Real.rpow_pos_of_pos hx.1 r).le
      exact hanti.antitoneOn (mem_Ioi.2 hx.1) (mem_Ioi.2 hy.1) hxy

theorem sign_eq (a t : ℝ) (h1 : t < 1 → a < 0) (h2 : 1 < t → 0 < a) (h3 : t = 1 → a = 0) :
    SignType.sign a = SignType.sign (t - 1) := by
  rcases lt_trichotomy t 1 with h | h | h
  · rw [sign_neg (h1 h), sign_neg (by linarith)]
  · rw [h3 h, h]
    simp
  · rw [sign_pos (h2 h), sign_pos (by linarith)]

theorem eq_case (p : ℝ) (hp : p < 0) :
    (1 < τ p p ∧ IsMaxOn (g p p) (Set.Ioi 0) (τ p p)) ∧
    (∀ t : ℝ, 0 < t → SignType.sign (g p p t) = SignType.sign (t - 1)) ∧
    (StrictMonoOn (g p p) (Set.Ioo 0 (τ p p)) ∧ ConcaveOn ℝ (Set.Ioo 0 (τ p p)) (g p p)) := by
  have hg : g p p = fun t => t ^ p * Real.log t := by
    funext t
    simp [g]
  have hτ : τ p p = Real.exp (-1 / p) := by simp [τ]
  rw [hg, hτ]
  have hτ1 : 1 < Real.exp (-1 / p) := by
    rw [Real.one_lt_exp_iff]
    exact div_pos_of_neg_of_neg (by norm_num) hp
  have hc := core (fun t => t ^ p * Real.log t) (Real.exp (-1 / p)) (p - 1)
    (fun t => p * Real.log t + 1) (by linarith) (Real.exp_pos _)
    (fun t ht => by
      have := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).mul (Real.hasDerivAt_log ht.ne')
      refine HasDerivAt.congr_deriv (f := fun t => t ^ p * Real.log t) this ?_
      rw [Real.rpow_sub_one ht.ne']
      field_simp)
    (fun x hx y _ hxy => by
      have := Real.log_lt_log hx hxy
      have := mul_lt_mul_of_neg_left this hp
      simpa using this)
    (by
      have hp0 : p ≠ 0 := hp.ne
      rw [Real.log_exp]
      field_simp
      ring)
  refine ⟨⟨hτ1, hc.1⟩, ?_, hc.2⟩
  intro t ht
  refine sign_eq _ t (fun h => ?_) (fun h => ?_) (fun h => ?_)
  · exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht p) (Real.log_neg ht h)
  · exact mul_pos (Real.rpow_pos_of_pos ht p) (Real.log_pos h)
  · simp [h]

theorem ne_case (p q : ℝ) (hp : p < 0) (hq : q < 0) (hpq : p ≠ q) :
    (1 < τ p q ∧ IsMaxOn (g p q) (Set.Ioi 0) (τ p q)) ∧
    (∀ t : ℝ, 0 < t → SignType.sign (g p q t) = SignType.sign (t - 1)) ∧
    (StrictMonoOn (g p q) (Set.Ioo 0 (τ p q)) ∧ ConcaveOn ℝ (Set.Ioo 0 (τ p q)) (g p q)) := by
  have hg : g p q = fun t => (t ^ p - t ^ q) / (p - q) := by
    funext t
    simp [g, hpq]
  have hτ : τ p q = (p / q) ^ (1 / (q - p)) := by simp [τ, hpq]
  rw [hg, hτ]
  have hpq0 : 0 < p / q := div_pos_of_neg_of_neg hp hq
  have hd : p - q ≠ 0 := sub_ne_zero.2 hpq
  have hd' : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hpq)
  have hτ0 : 0 < (p / q) ^ (1 / (q - p)) := Real.rpow_pos_of_pos hpq0 _
  have hτ1 : 1 < (p / q) ^ (1 / (q - p)) := by
    rcases lt_or_gt_of_ne hpq with h | h
    · refine Real.one_lt_rpow ?_ (one_div_pos.2 (by linarith))
      rw [one_lt_div_of_neg hq]
      exact h
    · refine Real.one_lt_rpow_of_pos_of_lt_one_of_neg hpq0 ?_ (one_div_neg.2 (by linarith))
      rw [div_lt_one_of_neg hq]
      exact h
  have hτpow : ((p / q) ^ (1 / (q - p))) ^ (p - q) = q / p := by
    rw [← Real.rpow_mul hpq0.le]
    have : 1 / (q - p) * (p - q) = -1 := by
      field_simp
      ring
    rw [this, Real.rpow_neg_one, inv_div]
  have hc := core (fun t => (t ^ p - t ^ q) / (p - q)) ((p / q) ^ (1 / (q - p))) (q - 1)
    (fun t => (p * t ^ (p - q) - q) * (p - q)⁻¹) (by linarith) hτ0
    (fun t ht => by
      have := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).sub
        (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht.ne'))).div_const (p - q)
      refine HasDerivAt.congr_deriv (f := fun t => (t ^ p - t ^ q) / (p - q)) this ?_
      have e : t ^ (p - 1) = t ^ (q - 1) * t ^ (p - q) := by
        rw [← Real.rpow_add ht]
        congr 1
        ring
      rw [e]
      ring)
    (fun x hx y hy hxy => by
      rcases lt_or_gt_of_ne hpq with h | h
      · have h1 := Real.rpow_lt_rpow_of_neg hx hxy (sub_neg.2 h)
        have h2 := mul_lt_mul_of_neg_left h1 hp
        exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.2 (sub_neg.2 h))
      · have h1 := Real.rpow_lt_rpow (le_of_lt hx) hxy (sub_pos.2 h)
        have h2 := mul_lt_mul_of_neg_left h1 hp
        exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 (sub_pos.2 h)))
    (by
      rw [hτpow]
      have hp0 : p ≠ 0 := hp.ne
      have : p * (q / p) - q = 0 := by
        field_simp
        ring
      rw [this, zero_mul])
  refine ⟨⟨hτ1, hc.1⟩, ?_, hc.2⟩
  intro t ht
  refine sign_eq _ t (fun h => ?_) (fun h => ?_) (fun h => ?_)
  · rcases lt_or_gt_of_ne hpq with h' | h'
    · have := Real.rpow_lt_rpow_of_exponent_gt ht h h'
      exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    · have := Real.rpow_lt_rpow_of_exponent_gt ht h h'
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · rcases lt_or_gt_of_ne hpq with h' | h'
    · have := Real.rpow_lt_rpow_of_exponent_lt h h'
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · have := Real.rpow_lt_rpow_of_exponent_lt h h'
      exact div_pos (by linarith) (by linarith)
  · simp [h]

end OMA.S_arxiv_2112_01976.Proof

open OMA.S_arxiv_2112_01976 OMA.S_arxiv_2112_01976.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01976.main := by
  intro p q hp hq
  by_cases hpq : p = q
  · subst hpq
    exact eq_case p hp
  · exact ne_case p q hp hq hpq
