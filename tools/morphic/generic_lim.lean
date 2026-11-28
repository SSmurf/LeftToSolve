
theorem W_flatMap_ge (f : ℕ → List ℕ) (p q th : ℝ) (h0 : th * p ≤ W p q (f 0))
    (h1 : ∀ y, th * q ≤ W p q (f (y + 1))) (u : List ℕ) :
    th * W p q u ≤ W p q (u.flatMap f) := by
  induction u with
  | nil => simp [W]
  | cons x u ih =>
    rw [List.flatMap_cons, W_append]
    rcases x with _ | x
    · have := h0
      simp only [W, wt]
      linarith
    · have := h1 x
      simp only [W, wt]
      linarith

theorem W_le_len (p q M : ℝ) (hp : p ≤ M) (hq : q ≤ M) (u : List ℕ) :
    W p q u ≤ M * (u.length : ℝ) := by
  induction u with
  | nil => simp [W]
  | cons x u ih =>
    rcases x with _ | x <;> simp only [W, wt, List.length_cons] <;> push_cast <;> linarith

theorem chain_len_mono (w : ℕ → List ℕ) (hw : Chain w) {j k : ℕ} (h : j ≤ k) :
    (w j).length ≤ (w k).length := by
  obtain ⟨t, ht⟩ := chain_mono w hw h
  rw [ht, List.length_append]
  omega

/-- Sublinearity of the discrepancy from a bound per level. -/
theorem sublin (w : ℕ → List ℕ) (hw : Chain w) (l : ℕ) (r : ℝ) (D : ℕ → ℝ) (A ρ c θ : ℝ)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hρθ : ρ < θ) (hc : 0 < c)
    (H1 : ∀ k L, L < (w k).length → |r * (((w k).take L).count l : ℝ) - L| ≤ D k)
    (H2a : ∀ k, D (k + 1) ≤ A * ρ ^ k) (H2b : ∀ k, c * θ ^ k ≤ ((w k).length : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L0 : ℕ, ∀ K L, L0 ≤ L → L < (w K).length →
      |r * (((w K).take L).count l : ℝ) - L| ≤ ε * L := by
  have hθ : 0 < θ := lt_of_le_of_lt hρ hρθ
  have hq0 : 0 ≤ ρ / θ := div_nonneg hρ hθ.le
  have hq1 : ρ / θ < 1 := (div_lt_one hθ).2 hρθ
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hpos : 0 < ε * c / (A + 1) := by positivity
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
  refine ⟨(w j).length, fun K L hL0 hLK => ?_⟩
  have hex : ∃ k, L < (w k).length := ⟨K, hLK⟩
  have hk := Nat.find_spec hex
  have hkj : j < Nat.find hex := by
    by_contra h
    have := chain_len_mono w hw (Nat.le_of_not_lt h)
    omega
  obtain ⟨k', hk'⟩ : ∃ k', Nat.find hex = k' + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin : ¬ L < (w k').length := Nat.find_min hex (by omega)
  have hlen : ((w k').length : ℝ) ≤ L := by exact_mod_cast Nat.le_of_not_lt hmin
  rw [hk'] at hk
  have h1 := H1 (k' + 1) L hk
  have e1 := chain_count w hw l (k' + 1) L hk.le
  have e2 := chain_count w hw l K L hLK.le
  rw [← e2, e1]
  have h2 := H2a k'
  have h3 := H2b k'
  have h4 := hj k' (by omega)
  have hθk : 0 < θ ^ k' := pow_pos hθ k'
  have h5 : ρ ^ k' = (ρ / θ) ^ k' * θ ^ k' := by
    rw [div_pow, div_mul_cancel₀ _ hθk.ne']
  have h6 : (ρ / θ) ^ k' * (A + 1) < ε * c := by
    rw [lt_div_iff₀ (by linarith)] at h4
    exact h4
  have hqk : 0 ≤ (ρ / θ) ^ k' := pow_nonneg hq0 k'
  have h7 : A * ρ ^ k' ≤ ε * (c * θ ^ k') := by
    rw [h5]
    nlinarith [mul_nonneg hqk hθk.le, mul_le_mul_of_nonneg_right h6.le hθk.le]
  calc |r * (((w (k' + 1)).take L).count l : ℝ) - L| ≤ D (k' + 1) := h1
    _ ≤ A * ρ ^ k' := h2
    _ ≤ ε * (c * θ ^ k') := h7
    _ ≤ ε * (w k').length := mul_le_mul_of_nonneg_left h3 hε.le
    _ ≤ ε * L := mul_le_mul_of_nonneg_left hlen hε.le

theorem lim_generic (w : ℕ → List ℕ) (hw : Chain w) (l : ℕ) (r : ℝ) (hr : 0 < r)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ K L, L0 ≤ L → L < (w K).length →
      |r * (((w K).take L).count l : ℝ) - L| ≤ ε * L) :
    Filter.Tendsto (fun n : ℕ =>
      (Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (n - 1) : ℝ) / n)
      Filter.atTop (nhds r) := by
  have hinf : (Set.ofPred (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l)).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨L0, h0⟩ := hsub (1 / 2) (by norm_num)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * r * (hfin.toFinset.card : ℝ))
    have hlen := chain_len w hw (L0 + M + 1)
    have h1 := h0 (L0 + M + 1) (L0 + M) (by omega) (by omega)
    have h2 := chain_count w hw l (L0 + M + 1) (L0 + M) (by omega)
    have h3 : Nat.count (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (L0 + M + 1) ≤
        hfin.toFinset.card := Nat.count_le_card hfin _
    rw [h2] at h3
    have h4 : (((w (L0 + M + 1)).take (L0 + M)).count l : ℝ) ≤ (hfin.toFinset.card : ℝ) := by
      exact_mod_cast h3
    rw [abs_le] at h1
    push_cast at h1
    have hL0 : (0 : ℝ) ≤ L0 := Nat.cast_nonneg L0
    nlinarith [h1.1, mul_le_mul_of_nonneg_left h4 hr.le]
  rw [Metric.tendsto_atTop]
  intro η hη
  have hε : 0 < min (1 / 2) (η / (8 * r)) := lt_min (by norm_num) (by positivity)
  obtain ⟨L0, h0⟩ := hsub _ hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (1 + r) / η)
  refine ⟨L0 + M + 2, fun n hn => ?_⟩
  obtain ⟨K, L, hL, -, han, hcnt⟩ := chain_nth w hw l hinf n (by omega)
  have hcl : ((w K).take L).count l ≤ L := by
    have := List.count_le_length (a := l) (l := (w K).take L)
    rw [List.length_take] at this
    omega
  have h1 := h0 K L (by omega) hL
  have he1 : min (1 / 2) (η / (8 * r)) ≤ 1 / 2 := min_le_left _ _
  have he2 : min (1 / 2) (η / (8 * r)) ≤ η / (8 * r) := min_le_right _ _
  have hn' : (n : ℝ) = (((w K).take L).count l : ℝ) + 1 := by
    rw [← hcnt]
    push_cast
    ring
  have hnM : (M : ℝ) + 2 ≤ n := by
    have : M + 2 ≤ n := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hLn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [han, Real.dist_eq]
  push_cast
  rw [abs_le] at h1
  have hX : (L : ℝ) ≤ 2 * r * n := by nlinarith [h1.1, h1.2]
  have he3 : min (1 / 2) (η / (8 * r)) * (8 * r) ≤ η := by
    have := mul_le_mul_of_nonneg_right he2 (show (0 : ℝ) ≤ 8 * r by positivity)
    rwa [div_mul_cancel₀ _ (show (8 * r : ℝ) ≠ 0 by positivity)] at this
  have hMη : 2 * (1 + r) < η * n := by
    rw [div_lt_iff₀ hη] at hM
    nlinarith
  have e : ((L : ℝ) + 1) / n - r = ((L : ℝ) + 1 - r * n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, abs_lt]
  have hεL : min (1 / 2) (η / (8 * r)) * L ≤ η * n / 4 := by
    have := mul_le_mul_of_nonneg_left hX hε.le
    nlinarith
  constructor <;> nlinarith [h1.1, h1.2]
