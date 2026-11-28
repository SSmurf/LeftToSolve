
theorem inf_generic (w : ℕ → List ℕ) (hw : Chain w) (l : ℕ) (r : ℝ) (hr : 0 < r)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ K L, L0 ≤ L → L < (w K).length →
      |r * (((w K).take L).count l : ℝ) - L| ≤ ε * L) :
    (Set.ofPred (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l)).Infinite := by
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

theorem nth_shift (p q : ℕ → Prop) (hq : ∀ j, q j ↔ (1 ≤ j ∧ p (j - 1)))
    (hinf : (Set.ofPred q).Infinite) (k : ℕ) : Nat.nth p k + 1 = Nat.nth q k := by
  classical
  have hc : ∀ m, Nat.count q (m + 1) = Nat.count p m := by
    intro m
    induction m with
    | zero =>
      have h0 : ¬ q 0 := by
        rw [hq]
        omega
      simp [Nat.count_succ, h0]
    | succ m ih =>
      rw [Nat.count_succ, ih, Nat.count_succ]
      have hm : q (m + 1) ↔ p m := by
        rw [hq]
        simp
      simp [hm]
  have hj : q (Nat.nth q k) := Nat.nth_mem_of_infinite hinf k
  have hcn : Nat.count q (Nat.nth q k) = k := Nat.count_nth_of_infinite hinf k
  obtain ⟨h1, hp⟩ := (hq _).1 hj
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' h1
  rw [ht] at hcn hp ⊢
  rw [hc] at hcn
  rw [Nat.add_sub_cancel] at hp
  have h := Nat.nth_count hp
  rw [hcn] at h
  rw [h]
