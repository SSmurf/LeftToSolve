import OMAStatements.S_arxiv_2011_07708
import Mathlib

namespace OMA.Aux201107708
open OMA.S_arxiv_2011_07708

lemma val_fact (p : ℕ) [Fact p.Prime] : ∀ m : ℕ,
    padicValNat p m.factorial = ∑ i ∈ Finset.Ioc 0 m, padicValNat p i := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), ih,
      Finset.sum_Ioc_succ_top (Nat.zero_le m)]
    ring

lemma dig_add (p : ℕ) (hp : 1 < p) (q r : ℕ) (hr : r < p) :
    Dig p (p * q + r) = r + Dig p q := by
  unfold Dig
  rcases Nat.eq_zero_or_pos (p * q + r) with h | h
  · have hr0 : r = 0 := by omega
    have hq0 : q = 0 := by
      have h3 : p * q = 0 := by omega
      rcases Nat.mul_eq_zero.mp h3 with h' | h'
      · omega
      · exact h'
    subst hr0; subst hq0; simp
  · rw [Nat.digits_def' hp h]
    have h1 : (p * q + r) % p = r := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
    have h2 : (p * q + r) / p = q := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]; simp
    rw [h1, h2]; simp

end OMA.Aux201107708

open OMA.S_arxiv_2011_07708 OMA.Aux201107708 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_07708.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  constructor
  · intro m1 m2 h1 h12
    have hA : ∀ m : ℕ, ((p : ℚ) - 1) * (padicValNat p m.factorial : ℚ) = (m : ℚ) - Dig p m := by
      intro m
      have h := sub_one_mul_padicValNat_factorial (p := p) m
      have hle : (Nat.digits p m).sum ≤ m := Nat.digit_sum_le p m
      have h' : ((p - 1 : ℕ) : ℚ) * (padicValNat p m.factorial : ℚ)
          = ((m - (Nat.digits p m).sum : ℕ) : ℚ) := by exact_mod_cast h
      rw [Nat.cast_sub hp1.le, Nat.cast_sub hle] at h'
      simpa [Dig] using h'
    have hs := Finset.sum_Ioc_consecutive (fun i => padicValNat p i) (Nat.zero_le m1) h12.le
    rw [← val_fact, ← val_fact] at hs
    have hs' : ((∑ i ∈ Finset.Ioc m1 m2, padicValNat p i : ℕ) : ℚ)
        = (padicValNat p m2.factorial : ℚ) - padicValNat p m1.factorial := by
      have h3 : ((padicValNat p m1.factorial + ∑ i ∈ Finset.Ioc m1 m2, padicValNat p i : ℕ) : ℚ)
          = (padicValNat p m2.factorial : ℚ) := by exact_mod_cast hs
      rw [Nat.cast_add] at h3
      linarith
    rw [hs']
    have hp' : ((p : ℚ) - 1) ≠ 0 := by
      have : (1 : ℚ) < p := by exact_mod_cast hp1
      linarith
    rw [eq_div_iff hp']
    linear_combination hA m2 - hA m1
  · intro n m hn hm hmp
    obtain ⟨c, hc⟩ : ∃ c, c = ⌈(m : ℚ) / p⌉₊ := ⟨_, rfl⟩
    rw [← hc]
    have h1 : m ≤ p * c := by
      have h3 := Nat.le_ceil ((m : ℚ) / p)
      rw [← hc, div_le_iff₀ hpQ] at h3
      have : (m : ℚ) ≤ ((p * c : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have hcpos : 0 < c := by rw [hc]; exact Nat.ceil_pos.mpr (by positivity)
    have h2 : p * c < m + p := by
      have h3 : (c - 1 : ℕ) < ⌈(m : ℚ) / p⌉₊ := by rw [← hc]; omega
      rw [Nat.lt_ceil, lt_div_iff₀ hpQ] at h3
      have h4 : (c - 1) * p < m := by exact_mod_cast h3
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h4
      have : p * (c' + 1) = c' * p + p := by ring
      omega
    have hcn : c ≤ n := by
      rw [hc]
      apply Nat.ceil_le.mpr
      rw [div_le_iff₀ hpQ]
      have : (m : ℚ) < ((p * n : ℕ) : ℚ) := by exact_mod_cast hmp
      push_cast at this
      linarith
    have e : p * n - m = p * (n - c) + (p * c - m) := by
      have h3 : p * (n - c) = p * n - p * c := Nat.mul_sub p n c
      have h4 : p * c ≤ p * n := Nat.mul_le_mul_left p hcn
      omega
    rw [e, dig_add p hp1 (n - c) (p * c - m) (by omega)]
    omega
