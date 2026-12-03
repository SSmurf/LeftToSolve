import OMAStatements.S_mo_484064
import Mathlib

namespace OMA.S_mo_484064.Proof

theorem factor_gt (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hd : q ∣ 2 ^ p - 1) : p < q := by
  have := Fact.mk hq
  have h1 : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_sub Nat.one_le_two_pow] at h0
    push_cast at h0
    exact sub_eq_zero.1 h0
  have h2 : (2 : ZMod q) ≠ 1 := by
    intro h
    have h01 : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero h01
  have h3 : orderOf (2 : ZMod q) = p := by
    have := Fact.mk hp
    exact orderOf_eq_prime h1 h2
  have h4 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at h1
    exact zero_ne_one h1
  have h5 := ZMod.orderOf_dvd_card_sub_one h4
  rw [h3] at h5
  have h6 := Nat.le_of_dvd (by have := hq.two_le; omega) h5
  have := hq.two_le
  omega

end OMA.S_mo_484064.Proof

open OMA.S_mo_484064.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have h2p : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne_zero
  have hn : 2 ^ p - 1 ≠ 0 := by omega
  have hΩ : p ^ (ArithmeticFunction.cardFactors (2 ^ p - 1)) ≤ 2 ^ p - 1 := by
    rw [ArithmeticFunction.cardFactors_apply]
    calc p ^ (2 ^ p - 1).primeFactorsList.length ≤ (2 ^ p - 1).primeFactorsList.prod :=
          List.pow_card_le_prod _ _ (fun q hq =>
            (factor_gt p q hp (Nat.prime_of_mem_primeFactorsList hq)
              (Nat.dvd_of_mem_primeFactorsList hq)).le)
      _ = 2 ^ p - 1 := Nat.prod_primeFactorsList hn
  have hΩ' : p ^ (ArithmeticFunction.cardFactors (2 ^ p - 1)) ≤ 2 ^ p := by omega
  have hr : (p : ℝ) ^ (ArithmeticFunction.cardFactors (2 ^ p - 1)) ≤ (2 : ℝ) ^ p := by
    exact_mod_cast hΩ'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlog : 0 < Real.log p := Real.log_pos hp1
  have h3 := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at h3
  have h4 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  rw [le_div_iff₀ hlog]
  have hp0 : (0 : ℝ) < p := by linarith
  nlinarith [mul_pos hp0 (sub_pos.2 h4)]
