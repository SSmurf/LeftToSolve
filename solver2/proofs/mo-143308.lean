import OMAStatements.S_mo_143308
import Mathlib

namespace OMA.Aux143308

noncomputable def x (m : ℕ) : ℕ → ℂ := fun i => if i = 0 then (2 - (m : ℂ)) / 2 else 1

lemma x_pos (m i : ℕ) (hi : i ≠ 0) : x m i = 1 := by simp [x, hi]

lemma x_zero (m : ℕ) : x m 0 = (2 - (m : ℂ)) / 2 := by simp [x]

lemma sum1 (m k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < m) :
    ∑ j ∈ Finset.range m, x m j * x m ((2 * k + m - j) % m) = 0 := by
  have h0 : (0:ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h2k : 2 * k ∈ (Finset.range m).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hk2⟩
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h2k]
  have t0 : x m 0 * x m ((2 * k + m - 0) % m) = (2 - (m : ℂ)) / 2 := by
    have : (2 * k + m - 0) % m = 2 * k := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hk2]
    rw [this, x_zero, x_pos m (2*k) (by omega), mul_one]
  have t1 : x m (2 * k) * x m ((2 * k + m - 2 * k) % m) = (2 - (m : ℂ)) / 2 := by
    have : (2 * k + m - 2 * k) % m = 0 := by
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    rw [this, x_zero, x_pos m (2*k) (by omega), one_mul]
  have rest : ∀ j ∈ ((Finset.range m).erase 0).erase (2 * k),
      x m j * x m ((2 * k + m - j) % m) = 1 := by
    intro j hj
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hj
    obtain ⟨hj2, hj0, hjm⟩ := hj
    have hne : (2 * k + m - j) % m ≠ 0 := by
      intro h
      have hd : m ∣ 2 * k + m - j := Nat.dvd_of_mod_eq_zero h
      obtain ⟨q, hq⟩ := hd
      have hq1 : q = 1 := by
        have h1 : 0 < q := by
          rcases Nat.eq_zero_or_pos q with h | h
          · rw [h] at hq; omega
          · exact h
        have h2 : q < 2 := by
          by_contra hc
          push Not at hc
          have : m * 2 ≤ m * q := Nat.mul_le_mul_left m hc
          omega
        omega
      rw [hq1, mul_one] at hq
      omega
    rw [x_pos m j hj0, x_pos m _ hne, mul_one]
  rw [t0, t1, Finset.sum_congr rfl rest, Finset.sum_const, Finset.card_erase_of_mem h2k,
    Finset.card_erase_of_mem h0, Finset.card_range, nsmul_eq_mul, mul_one]
  have hm2 : 2 ≤ m := by omega
  rw [show m - 1 - 1 = m - 2 from by omega, Nat.cast_sub hm2]
  push_cast
  ring

end OMA.Aux143308

open OMA.S_mo_143308 OMA.Aux143308 in
theorem OMA.solution : type_of% @OMA.S_mo_143308.main := by
  intro m hm hev
  obtain ⟨h, rfl⟩ := hev
  have hh : (h + h) / 2 = h := by omega
  show IsSolution (h + h) (x (h + h)) 1
  refine ⟨?_, ?_, ?_, ?_, by simp⟩
  · intro k hk
    rw [Finset.mem_Icc, hh] at hk
    exact sum1 (h + h) k hk.1 (by omega)
  · intro k hk
    rw [Finset.mem_Icc, hh] at hk
    have e1 : k % (h + h) = k := Nat.mod_eq_of_lt (by omega)
    have e2 : (h + h - k) % (h + h) = h + h - k := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, x_pos _ k (by omega), x_pos _ (h + h - k) (by omega), mul_one]
  · rw [hh, Nat.mod_eq_of_lt (by omega), x_pos _ h (by omega)]
  · intro k hk
    rw [Finset.mem_Icc, hh] at hk
    have e1 : k % (h + h) = k := Nat.mod_eq_of_lt (by omega)
    have e2 : (h + k) % (h + h) = h + k := Nat.mod_eq_of_lt (by omega)
    have e3 : (2 * k) % (h + h) = 2 * k := Nat.mod_eq_of_lt (by omega)
    rw [hh, e1, e2, e3, x_pos _ k (by omega), x_pos _ (h + k) (by omega),
      x_pos _ (2 * k) (by omega)]
    simp
