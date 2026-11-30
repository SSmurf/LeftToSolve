import OMAStatements.S_mo_104399
import Mathlib

namespace OMA.S_mo_104399.Proof

lemma pow_dvd (p : ℕ) (hp : 0 < p) : ∀ k n : ℕ, p * k ≤ n → p ^ k ∣ n.factorial := by
  intro k
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n hn
    obtain ⟨m, hm⟩ : ∃ m, p * (k+1) = m + 1 :=
      ⟨p * (k+1) - 1, by have : 0 < p * (k+1) := by positivity
                         omega⟩
    have hm' : p * k ≤ m := by rw [mul_add, mul_one] at hm; omega
    have h1 : p ^ (k+1) ∣ (m+1).factorial := by
      rw [Nat.factorial_succ, pow_succ, mul_comm]
      exact mul_dvd_mul ⟨k+1, hm.symm⟩ (ih m hm')
    exact h1.trans (Nat.factorial_dvd_factorial (by omega))

end OMA.S_mo_104399.Proof

open OMA.S_mo_104399.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_104399.main := by
  intro p hp
  have hp0 : 0 < p := hp.out.pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  suffices h : Summable (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) from
    ⟨_, h.hasSum⟩
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ n : ℕ, ‖(-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])‖ ≤ ((p:ℝ)⁻¹) ^ (n / p) := by
    intro n
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hd : ((p : ℤ) ^ (n / p)) ∣ (n.factorial : ℤ) := by
      exact_mod_cast pow_dvd p hp0 (n/p) n (Nat.mul_div_le n p)
    have := (Padic.norm_int_le_pow_iff_dvd (p := p) (n.factorial : ℤ) (n / p)).2 hd
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact_mod_cast this
  refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
  have h1 : Filter.Tendsto (fun n : ℕ => n / p) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 (fun b => ⟨b * p, fun n hn => (Nat.le_div_iff_mul_le hp0).2 hn⟩)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).comp h1
