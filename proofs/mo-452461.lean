import OMAStatements.S_mo_452461
import Mathlib

namespace OMA.Aux452461

theorem exists_prime_three : ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    have hp := Nat.minFac_prime hm1
    have hdvd := Nat.minFac_dvd m
    by_cases h3 : m.minFac % 4 = 3
    · exact ⟨m.minFac, hp, hdvd, h3⟩
    · obtain ⟨k, hk⟩ := hdvd
      have hp2 : m.minFac ≠ 2 := by
        intro h2
        rw [h2] at hk
        omega
      have hodd : m.minFac % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · exact absurd h hp2
        · exact h
      have hp1 : m.minFac % 4 = 1 := by omega
      have hk3 : k % 4 = 3 := by
        have e : (m.minFac * k) % 4 = ((m.minFac % 4) * (k % 4)) % 4 := Nat.mul_mod _ _ _
        rw [← hk, hp1, one_mul, hm] at e
        omega
      have hklt : k < m := by
        have h2 := hp.two_le
        have hkpos : 0 < k := by omega
        rw [hk]
        nlinarith
      obtain ⟨q, hq, hqk, hq3⟩ := ih k hklt hk3
      exact ⟨q, hq, hk ▸ Dvd.dvd.mul_left hqk _, hq3⟩

theorem ne_three (z : ℤ) (m : ℕ) (h : (m : ℤ) ∣ z ^ 2 + 1) : m % 4 ≠ 3 := by
  intro h3
  obtain ⟨p, hp, hpm, hp3⟩ := exists_prime_three m h3
  haveI : Fact p.Prime := ⟨hp⟩
  have hd : (p : ℤ) ∣ z ^ 2 + 1 := dvd_trans (Int.natCast_dvd_natCast.2 hpm) h
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ 2 + 1) p).2 hd
  push_cast at h0
  have hz : (z : ZMod p) ^ 2 = -1 := by linear_combination h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hz hp3

theorem ne_three_int (z d : ℤ) (hd : 0 < d) (h : d ∣ z ^ 2 + 1) : d % 4 ≠ 3 := by
  have e : ((d.natAbs : ℕ) : ℤ) = d := Int.natAbs_of_nonneg hd.le
  have := ne_three z d.natAbs (by rw [e]; exact h)
  omega

theorem sq_mod (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have : x ^ 2 = 4 * (k * k) := by rw [hk]; ring
    omega
  · right
    have : x ^ 2 = 4 * (k * k + k) + 1 := by rw [hk]; ring
    omega

end OMA.Aux452461

open OMA.Aux452461 in
theorem OMA.solution : type_of% @OMA.S_mo_452461.main := by
  constructor
  · rintro ⟨x, y, z, h⟩
    have hprod : (-y) * (y + x ^ 2) = z ^ 2 + 1 := by linear_combination -h
    have hzpos : 0 < z ^ 2 + 1 := by positivity
    have hx0 : 0 ≤ x ^ 2 := by positivity
    have hy : y < 0 := by
      by_contra hy
      push_neg at hy
      have : (-y) * (y + x ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    have he : 0 < y + x ^ 2 := by
      by_contra he
      push_neg at he
      have : 0 ≤ y * (y + x ^ 2) := mul_nonneg_of_nonpos_of_nonpos hy.le he
      nlinarith
    have d3 := ne_three_int z (-y) (by linarith) ⟨y + x ^ 2, hprod.symm⟩
    have e3 := ne_three_int z (y + x ^ 2) he ⟨-y, by rw [← hprod]; ring⟩
    have hm : ((-y) * (y + x ^ 2)) % 4 = (((-y) % 4) * ((y + x ^ 2) % 4)) % 4 := Int.mul_emod _ _ _
    rw [hprod] at hm
    have hz := sq_mod z
    have hx := sq_mod x
    have b1 := Int.emod_nonneg (-y) (by norm_num : (4 : ℤ) ≠ 0)
    have b2 := Int.emod_lt_of_pos (-y) (by norm_num : (0 : ℤ) < 4)
    have b3 := Int.emod_nonneg (y + x ^ 2) (by norm_num : (4 : ℤ) ≠ 0)
    have b4 := Int.emod_lt_of_pos (y + x ^ 2) (by norm_num : (0 : ℤ) < 4)
    have c1 : (-y) % 4 = 0 ∨ (-y) % 4 = 1 ∨ (-y) % 4 = 2 := by omega
    have c2 : (y + x ^ 2) % 4 = 0 ∨ (y + x ^ 2) % 4 = 1 ∨ (y + x ^ 2) % 4 = 2 := by omega
    rcases c1 with c1 | c1 | c1 <;> rcases c2 with c2 | c2 | c2 <;> rw [c1, c2] at hm <;>
      norm_num at hm <;> omega
  · exact ⟨3 / 2, -1, 1 / 2, by norm_num⟩
