import OMAStatements.S_mo_72634
import Mathlib

namespace OMA.Aux72634

open OMA.S_mo_72634

theorem notfact (m q1 q2 : ℕ) (h1 : q1.Prime) (h2 : q2.Prime) (h1' : 2 < q1) (h2' : 2 < q2)
    (hd : q1 * q2 ∣ m) : ¬ IsFactorable 2 m := by
  rintro ⟨P, n, rfl, ⟨_, hsm⟩, hP⟩
  have hq1n : ¬ q1 ∣ n := fun h => by
    have := hsm q1 h1 h
    omega
  have hq2n : ¬ q2 ∣ n := fun h => by
    have := hsm q2 h2 h
    omega
  have hq1 : q1 ∣ P * n := dvd_trans (dvd_mul_right q1 q2) hd
  have hq1P : q1 ∣ P := (h1.dvd_mul.1 hq1).resolve_right hq1n
  rcases hP with rfl | ⟨hPp, _⟩
  · exact h1.one_lt.ne' (Nat.dvd_one.1 hq1P)
  · have he : q1 = P := (Nat.prime_dvd_prime_iff_eq h1 hPp).1 hq1P
    subst he
    exact hq2n ((Nat.mul_dvd_mul_iff_left h1.pos).1 hd)

end OMA.Aux72634

open OMA.S_mo_72634 OMA.Aux72634 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72634.main) := by
  intro h
  obtain ⟨m, hlo, hhi, hf⟩ := h 2324 (by norm_num)
  have hc : Nat.clog 2 2324 ≤ 12 := Nat.clog_le_of_le_pow (by norm_num)
  have hlo' : 2312 ≤ m := by omega
  revert hf
  interval_cases m
  · exact notfact _ 17 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 13 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 5 463 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 3 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 7 331 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 19 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 3 773 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 5 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 11 211 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 23 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact notfact _ 7 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
