import OMAStatements.S_arxiv_2003_04134

open OMA.S_arxiv_2003_04134

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_04134.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hmemD : ∀ k, k ∈ D n ↔ k ∣ n ∧ (n / k) % 2 = n % 2 := by
    intro k
    simp [D, Nat.mem_divisors, hn0]
  refine ⟨?_, ?_⟩
  · have h1 : (D n).card = ∑ d ∈ n.divisors, if d % 2 = n % 2 then 1 else 0 := by
      rw [D, Finset.card_filter]
      exact Nat.sum_div_divisors n (fun d => if d % 2 = n % 2 then 1 else 0)
    rw [h1, Finset.card_filter]
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have hsplit : ∀ d : ℕ, (if d % 2 = n % 2 then 1 else 0) =
          (if d % 4 = 0 then 1 else 0) + (if d % 4 = 2 then 1 else 0) := by
        intro d
        rw [hpar]
        split_ifs <;> omega
      have hsplit2 : ∀ d : ℕ, (if d % 4 ≠ 2 then 1 else 0) =
          (if d % 4 = 0 then 1 else 0) + (if d % 2 = 1 then 1 else 0) := by
        intro d
        split_ifs <;> omega
      simp_rw [hsplit, hsplit2, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.card_filter, ← Finset.card_filter]
      apply Finset.card_nbij' (fun d => d / 2) (fun d => 2 * d)
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd ⊢
        refine ⟨⟨(Nat.div_dvd_of_dvd (show 2 ∣ d by omega)).trans hd.1.1, hn0⟩, by omega⟩
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd ⊢
        have hco : Nat.Coprime 2 d := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd.2)
        refine ⟨⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hco (Nat.dvd_of_mod_eq_zero hpar) hd.1.1,
          hn0⟩, by omega⟩
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd
        show 2 * (d / 2) = d
        omega
      · intro d hd
        show 2 * d / 2 = d
        omega
    · apply Finset.sum_congr rfl
      intro d hd
      have hd1 : d % 2 = 1 := by
        obtain ⟨c, hc⟩ := (Nat.mem_divisors.mp hd).1
        rcases Nat.mod_two_eq_zero_or_one d with h | h
        · obtain ⟨e, he⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
          have : n = 2 * (e * c) := by
            rw [hc, he]
            ring
          omega
        · exact h
      rw [hpar]
      split_ifs <;> omega
  · intro m hm
    obtain ⟨g, hg⟩ : ∃ g, n.gcd m = g := ⟨_, rfl⟩
    have hgpos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left m hn
    obtain ⟨q, hq⟩ : g ∣ n := hg ▸ Nat.gcd_dvd_left n m
    have hdivk : ∀ k, 0 < k → ∀ r, n = k * r → n / k = r := by
      intro k hk r hr
      rw [hr, Nat.mul_div_cancel_left r hk]
    have hCiff : ∀ k, C n k m ↔ (g = k ∨ ((n / k) % 4 = 2 ∧ g = 2 * k)) := by
      intro k
      simp only [C, hg, hm, true_and]
    by_cases hcase : q % 2 = n % 2
    · refine ⟨g, ⟨(hmemD g).mpr ⟨⟨q, hq⟩, by rw [hdivk g hgpos q hq]; exact hcase⟩,
        (hCiff g).mpr (Or.inl rfl)⟩, ?_⟩
      rintro k' ⟨-, hk'C⟩
      rcases (hCiff k').mp hk'C with h | ⟨h4, h2⟩
      · exact h.symm
      · exfalso
        have hk'pos : 0 < k' := by omega
        have hn2 : n = k' * (2 * q) := by
          rw [hq, h2]
          ring
        have h3 := hdivk k' hk'pos (2 * q) hn2
        have hn2' : n = 2 * (k' * q) := by
          rw [hn2]
          ring
        omega
    · have hq1 : q % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one q with h | h
        · exfalso
          apply hcase
          obtain ⟨r, hr⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
          have : n = 2 * (g * r) := by
            rw [hq, hr]
            ring
          omega
        · exact h
      have hn2 : n % 2 = 0 := by omega
      have hg2 : g % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one g with h | h
        · exact h
        · exfalso
          obtain ⟨s, hs⟩ : ∃ s, g = 2 * s + 1 := ⟨g / 2, by omega⟩
          obtain ⟨t, ht⟩ : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
          have : n = 2 * (2 * s * t + s + t) + 1 := by
            rw [hq, hs, ht]
            ring
          omega
      obtain ⟨k, hk⟩ : ∃ k, g = 2 * k := ⟨g / 2, by omega⟩
      have hkpos : 0 < k := by omega
      have hnk : n = k * (2 * q) := by
        rw [hq, hk]
        ring
      have h3 := hdivk k hkpos (2 * q) hnk
      refine ⟨k, ⟨(hmemD k).mpr ⟨⟨2 * q, hnk⟩, by rw [h3]; omega⟩,
        (hCiff k).mpr (Or.inr ⟨by rw [h3]; omega, hk⟩)⟩, ?_⟩
      rintro k' ⟨hk'D, hk'C⟩
      rcases (hCiff k').mp hk'C with h | ⟨-, h2⟩
      · exfalso
        rw [← h] at hk'D
        have := ((hmemD g).mp hk'D).2
        rw [hdivk g hgpos q hq] at this
        exact hcase this
      · omega
