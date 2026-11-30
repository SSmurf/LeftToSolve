import OMAStatements.S_arxiv_2610_40245

open OMA.S_arxiv_2610_40245

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40245.main := by
  have memS : ∀ (k : ℕ) (i : ℤ), i ∈ S k ↔ i ≠ 1 ∧ 0 ≤ i ∧ i ≤ k := by
    intro k i
    simp only [S, Finset.mem_erase, Finset.mem_Icc]
  have hcard : ∀ (m n : ℕ) (t : ℤ), 0 ≤ t → t ≤ m → t ≤ n →
      P m n t = (((Finset.Icc (0 : ℤ) t).erase 1).erase (t - 1)).card := by
    intro m n t ht0 htm htn
    unfold P
    apply Finset.card_bij (fun p _ => p.1)
    · rintro ⟨a, b⟩ hp
      rw [Finset.mem_filter, Finset.mem_product, memS, memS] at hp
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      change a + b = t at h3
      change a ≠ 1 ∧ 0 ≤ a ∧ a ≤ m at h1
      change b ≠ 1 ∧ 0 ≤ b ∧ b ≤ n at h2
      change a ≠ t - 1 ∧ a ≠ 1 ∧ 0 ≤ a ∧ a ≤ t
      omega
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' h
      rw [Finset.mem_filter] at hp hp'
      change a = a' at h
      have e1 : a + b = t := hp.2
      have e2 : a' + b' = t := hp'.2
      exact Prod.ext h (show b = b' by omega)
    · intro a ha
      refine ⟨(a, t - a), ?_, rfl⟩
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc] at ha
      rw [Finset.mem_filter, Finset.mem_product, memS, memS]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change a ≠ 1 ∧ 0 ≤ a ∧ a ≤ m
        omega
      · change t - a ≠ 1 ∧ 0 ≤ t - a ∧ t - a ≤ n
        omega
      · change a + (t - a) = t
        ring
  have hset : ∀ (m n : ℕ) (t : ℤ), t ≤ m → t ≤ n →
      (↑((S m ×ˢ S n).filter (fun p : ℤ × ℤ => p.1 + p.2 = t)) : Set (ℤ × ℤ)) =
        {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.1 ≠ 1 ∧ 0 ≤ p.2 ∧ p.2 ≠ 1 ∧ p.1 + p.2 = t} := by
    intro m n t htm htn
    ext ⟨a, b⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, memS, memS, Set.mem_ofPred_eq]
    change ((a ≠ 1 ∧ 0 ≤ a ∧ a ≤ m) ∧ (b ≠ 1 ∧ 0 ≤ b ∧ b ≤ n)) ∧ a + b = t ↔
      0 ≤ a ∧ a ≠ 1 ∧ 0 ≤ b ∧ b ≠ 1 ∧ a + b = t
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro m n i₁ i₂ h1 h2
    rw [memS] at h1 h2
    omega
  · intro m n t ht
    unfold P
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hp
    rw [Finset.mem_product, memS, memS] at hp
    change (a ≠ 1 ∧ 0 ≤ a ∧ a ≤ m) ∧ (b ≠ 1 ∧ 0 ≤ b ∧ b ≤ n) at hp
    change ¬ a + b = t
    omega
  · intro m n t htm htn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold P
      rw [← Set.ncard_coe_finset, hset m n t htm htn]
    · intro ht
      subst ht
      rw [hcard m n 0 le_rfl htm htn]
      decide
    · intro ht
      subst ht
      rw [hcard m n 1 (by norm_num) htm htn]
      decide
    · intro ht
      subst ht
      rw [hcard m n 2 (by norm_num) htm htn]
      decide
    · intro ht
      rw [hcard m n t (by omega) htm htn]
      have h1 : (1 : ℤ) ∈ Finset.Icc (0 : ℤ) t := by
        rw [Finset.mem_Icc]
        omega
      have h2 : t - 1 ∈ (Finset.Icc (0 : ℤ) t).erase 1 := by
        rw [Finset.mem_erase, Finset.mem_Icc]
        omega
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Int.card_Icc]
      have h3 : ((t + 1 - 0).toNat : ℤ) = t + 1 - 0 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ t + 1 - 0 by omega)
      omega
