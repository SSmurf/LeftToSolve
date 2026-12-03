import OMAStatements.S_mo_260740
import Mathlib

namespace OMA.Aux260740

open OMA.S_mo_260740

theorem bad_iff (n i a : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) (ha1 : 2 ≤ a) (ha2 : a ≤ n + 1) :
    (i + a) % n = 0 ↔ a = if i = n - 1 then n + 1 else n - i := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, mul_zero] at hc
        omega
      · exact h0
    have hc2 : c ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ c := by omega
      have : n * 3 ≤ n * c := Nat.mul_le_mul_left n h3
      omega
    interval_cases c
    · split_ifs with hif <;> omega
    · split_ifs with hif <;> omega
  · intro h
    split_ifs at h with hif
    · have e : i + a = n * 2 := by omega
      rw [e]
      exact Nat.mul_mod_right n 2
    · have e : i + a = n := by omega
      rw [e]
      exact Nat.mod_self n

theorem inner (n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ((Finset.Icc 2 (n + 1)).filter fun a => (i + a) % n ≠ 0).card = n - 1 := by
  have hb : (if i = n - 1 then n + 1 else n - i) ∈ Finset.Icc 2 (n + 1) := by
    rw [Finset.mem_Icc]
    split_ifs with hif <;> omega
  have e : ((Finset.Icc 2 (n + 1)).filter fun a => (i + a) % n ≠ 0)
      = (Finset.Icc 2 (n + 1)).erase (if i = n - 1 then n + 1 else n - i) := by
    ext a
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun h => h3 ((bad_iff n i a hi1 hi2 h1 h2).2 h), h1, h2⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨h1, h2⟩, fun h => h3 ((bad_iff n i a hi1 hi2 h1 h2).1 h)⟩
  rw [e, Finset.card_erase_of_mem hb, Nat.card_Icc]
  omega

theorem key (n : ℕ)
    (inst : DecidablePred fun p : ℕ × ℕ => ∀ k : ℕ, k < 2 → ((syzygy n p.1 p.2)^[k] p).1 ≠ 0) :
    (@Finset.filter _ (fun p : ℕ × ℕ => ∀ k : ℕ, k < 2 → ((syzygy n p.1 p.2)^[k] p).1 ≠ 0) inst
      (Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 2 (n + 1))).card = (n - 1) ^ 2 := by
  have hfilt : @Finset.filter _ (fun p : ℕ × ℕ => ∀ k : ℕ, k < 2 →
      ((syzygy n p.1 p.2)^[k] p).1 ≠ 0) inst (Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 2 (n + 1))
      = Finset.filter (fun p : ℕ × ℕ => (p.1 + p.2) % n ≠ 0)
        (Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 2 (n + 1)) := by
    apply Finset.filter_congr
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    constructor
    · intro h
      have := h 1 (by norm_num)
      simpa [syzygy] using this
    · intro h k hk
      interval_cases k
      · simp only [Function.iterate_zero, id_eq]
        omega
      · simpa [syzygy] using h
  rw [hfilt, Finset.card_filter, Finset.sum_product]
  have hin : ∀ i ∈ Finset.Icc 1 (n - 1),
      ∑ a ∈ Finset.Icc 2 (n + 1), (if (i + a) % n ≠ 0 then 1 else 0) = n - 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [← Finset.card_filter]
    exact inner n i hi.1 hi.2
  rw [Finset.sum_congr rfl hin, Finset.sum_const, Nat.card_Icc, smul_eq_mul, sq]
  congr 1

end OMA.Aux260740

open OMA.S_mo_260740 OMA.Aux260740 in
theorem OMA.solution : type_of% @OMA.S_mo_260740.main := by
  intro n _
  unfold countAtLeastTwo
  exact key n _
