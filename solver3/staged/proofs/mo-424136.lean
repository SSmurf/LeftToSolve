import OMAStatements.S_mo_424136
import Mathlib

namespace OMA.S_mo_424136.Proof

theorem cardA (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => Multiset.card p.parts ≤ 2)).card = n / 2 + 1 := by
  rw [← Finset.card_range (n / 2 + 1)]
  symm
  refine Finset.card_bij
    (fun k hk => Nat.Partition.ofSums n ({k, n - k} : Multiset ℕ) (by
      have := Finset.mem_range.1 hk
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.Partition.ofSums]
    refine le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) ?_
    simp
  · intro k hk k' hk' h
    have hk1 := Finset.mem_range.1 hk
    have hk2 := Finset.mem_range.1 hk'
    have h2 := congrArg Nat.Partition.parts h
    simp only [Nat.Partition.ofSums] at h2
    have h3 : ∀ x, x ∈ Multiset.filter (fun x => x ≠ 0) ({k, n - k} : Multiset ℕ) ↔
        x ∈ Multiset.filter (fun x => x ≠ 0) ({k', n - k'} : Multiset ℕ) := by
      intro x
      rw [h2]
    simp only [Multiset.mem_filter, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at h3
    have a1 := h3 k
    have a2 := h3 k'
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hsum := p.parts_sum
    have hpos := fun i hi => p.parts_pos (i := i) hi
    have hc : Multiset.card p.parts = 0 ∨ Multiset.card p.parts = 1 ∨
        Multiset.card p.parts = 2 := by omega
    rcases hc with hc | hc | hc
    · rw [Multiset.card_eq_zero] at hc
      rw [hc] at hsum
      simp only [Multiset.sum_zero] at hsum
      refine ⟨0, by simp, ?_⟩
      apply Nat.Partition.ext
      simp only [Nat.Partition.ofSums]
      rw [hc, ← hsum]
      decide
    · rw [Multiset.card_eq_one] at hc
      obtain ⟨a, ha⟩ := hc
      rw [ha] at hsum
      simp only [Multiset.sum_singleton] at hsum
      have := hpos a (by rw [ha]; simp)
      refine ⟨0, by simp, ?_⟩
      apply Nat.Partition.ext
      simp only [Nat.Partition.ofSums]
      rw [ha, hsum]
      simp [Multiset.filter_singleton]
      omega
    · rw [Multiset.card_eq_two] at hc
      obtain ⟨x, y, hxy⟩ := hc
      rw [hxy] at hsum
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
      have hx := hpos x (by rw [hxy]; simp)
      have hy := hpos y (by rw [hxy]; simp)
      rcases le_total x y with hle | hle
      · refine ⟨x, by rw [Finset.mem_range]; omega, ?_⟩
        apply Nat.Partition.ext
        simp only [Nat.Partition.ofSums]
        rw [hxy]
        have e : n - x = y := by omega
        rw [e]
        apply Multiset.filter_eq_self.2
        intro a ha
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
        omega
      · refine ⟨y, by rw [Finset.mem_range]; omega, ?_⟩
        apply Nat.Partition.ext
        simp only [Nat.Partition.ofSums]
        rw [hxy]
        have e : n - y = x := by omega
        rw [e, Multiset.pair_comm]
        apply Multiset.filter_eq_self.2
        intro a ha
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
        omega

theorem sum12 (s : Multiset ℕ) (h1 : ∀ i ∈ s, 0 < i) (h2 : ∀ i ∈ s, i ≤ 2) :
    s.sum = s.count 1 + 2 * s.count 2 := by
  rw [Finset.sum_multiset_count_of_subset s ({1, 2} : Finset ℕ)]
  · simp [mul_comm]
  · intro i hi
    rw [Multiset.mem_toFinset] at hi
    have := h1 i hi
    have := h2 i hi
    simp
    omega

theorem cardB (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 2)).card = n / 2 + 1 := by
  rw [← Finset.card_range (n / 2 + 1)]
  symm
  refine Finset.card_bij
    (fun k hk => (⟨Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1, by
      intro i hi
      rw [Multiset.mem_add] at hi
      rcases hi with hi | hi
      · rw [Multiset.eq_of_mem_replicate hi]; norm_num
      · rw [Multiset.eq_of_mem_replicate hi]; norm_num, by
      have := Finset.mem_range.1 hk
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      omega⟩ : n.Partition)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    rw [Multiset.mem_add] at hi
    rcases hi with hi | hi
    · rw [Multiset.eq_of_mem_replicate hi]
    · rw [Multiset.eq_of_mem_replicate hi]; norm_num
  · intro k hk k' hk' h
    have h2 := congrArg (fun p : n.Partition => p.parts.count 2) h
    simpa [Multiset.count_replicate] using h2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hsum := p.parts_sum
    have hpos := fun i hi => p.parts_pos (i := i) hi
    have hs := sum12 p.parts hpos hp
    refine ⟨p.parts.count 2, by simp; omega, ?_⟩
    apply Nat.Partition.ext
    show Multiset.replicate (p.parts.count 2) 2 +
      Multiset.replicate (n - 2 * p.parts.count 2) 1 = p.parts
    ext a
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases ha2 : a = 2
    · subst ha2
      simp
    · by_cases ha1 : a = 1
      · subst ha1
        simp
        omega
      · have : a ∉ p.parts := by
          intro hmem
          have := hpos a hmem
          have := hp a hmem
          omega
        rw [Multiset.count_eq_zero_of_notMem this]
        simp [Ne.symm ha2, Ne.symm ha1]

end OMA.S_mo_424136.Proof

open OMA.S_mo_424136.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_424136.main := by
  intro n
  rw [cardA, cardB]
