import OMAStatements.S_mse_698138
import Mathlib

namespace OMA.S_mse_698138.Proof

theorem factor (n : ℤ) (hn : 2 ≤ n) (hnp : ¬ Prime n) :
    ∃ m q : ℤ, 2 ≤ m ∧ 2 ≤ q ∧ n = m * q := by
  rw [Int.prime_iff_natAbs_prime] at hnp
  have h2 : 2 ≤ n.natAbs := by omega
  obtain ⟨m, hmd, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 h2 hnp
  obtain ⟨q, hq⟩ := hmd
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q ≤ 1 := by omega
    interval_cases q
    · rw [mul_zero] at hq
      omega
    · rw [mul_one] at hq
      omega
  refine ⟨m, q, by exact_mod_cast hm2, by exact_mod_cast hq2, ?_⟩
  have h3 : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (by omega)
  rw [← h3, hq]
  push_cast
  ring

theorem notprime (m q : ℤ) (hm : 2 ≤ m) (hq : 2 ≤ q) : ¬ Prime (m * q) := by
  intro h
  rcases h.irreducible.isUnit_or_isUnit rfl with hu | hu <;>
  · rw [Int.isUnit_iff] at hu
    omega

theorem split6 (m : ℤ) : ∃ m' r : ℤ, 0 ≤ r ∧ r < 6 ∧ m = 6 * m' + r :=
  ⟨m / 6, m % 6, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), by omega⟩

end OMA.S_mse_698138.Proof

open OMA.S_mse_698138 OMA.S_mse_698138.Proof in
theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  unfold excluded
  constructor
  · rintro ⟨hp1, hp2⟩ ⟨a, b, ha, hb, h | h | h | h⟩
    · have e : 6 * k + 1 = (6 * a + 1) * (6 * b + 1) := by rw [h]; ring
      rw [e] at hp2
      exact notprime _ _ (by omega) (by omega) hp2
    · have e : 6 * k + 1 = (6 * a - 1) * (6 * b - 1) := by rw [h]; ring
      rw [e] at hp2
      exact notprime _ _ (by omega) (by omega) hp2
    · have e : 6 * k - 1 = (6 * a - 1) * (6 * b + 1) := by rw [h]; ring
      rw [e] at hp1
      exact notprime _ _ (by omega) (by omega) hp1
    · have e : 6 * k - 1 = (6 * a + 1) * (6 * b - 1) := by rw [h]; ring
      rw [e] at hp1
      exact notprime _ _ (by omega) (by omega) hp1
  · intro hne
    by_contra hnot
    rw [not_and_or] at hnot
    apply hne
    rcases hnot with h1 | h1
    · obtain ⟨m, q, hm, hq, e⟩ := factor (6 * k - 1) (by omega) h1
      obtain ⟨m', r, hr0, hr6, rfl⟩ := split6 m
      obtain ⟨q', s, hs0, hs6, rfl⟩ := split6 q
      have e' : 6 * k - 1 = 36 * (m' * q') + 6 * (m' * s) + 6 * (q' * r) + r * s := by
        rw [e]
        ring
      interval_cases r <;> interval_cases s <;>
        first
        | (exfalso; omega)
        | exact ⟨m', q' + 1, by omega, by omega, Or.inr (Or.inr (Or.inr (by linarith)))⟩
        | exact ⟨m' + 1, q', by omega, by omega, Or.inr (Or.inr (Or.inl (by linarith)))⟩
    · obtain ⟨m, q, hm, hq, e⟩ := factor (6 * k + 1) (by omega) h1
      obtain ⟨m', r, hr0, hr6, rfl⟩ := split6 m
      obtain ⟨q', s, hs0, hs6, rfl⟩ := split6 q
      have e' : 6 * k + 1 = 36 * (m' * q') + 6 * (m' * s) + 6 * (q' * r) + r * s := by
        rw [e]
        ring
      interval_cases r <;> interval_cases s <;>
        first
        | (exfalso; omega)
        | exact ⟨m', q', by omega, by omega, Or.inl (by linarith)⟩
        | exact ⟨m' + 1, q' + 1, by omega, by omega, Or.inr (Or.inl (by linarith))⟩
