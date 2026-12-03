import OMAStatements.S_mo_432649
import Mathlib

namespace OMA.Aux432649
open Finset

noncomputable def lam (v : ℕ) : ℤ := (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v)

theorem lam_mul (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) : lam (p * k) = - lam k := by
  unfold lam
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hk,
    ArithmeticFunction.cardFactors_apply_prime hp, pow_add]
  simp

theorem key (n p : ℕ) (hp : p.Prime) :
    ∑ v ∈ (Icc 1 n).filter (fun v => p ∣ v), lam v
      = - ∑ k ∈ (Icc 1 n).filter (fun k => p * k ≤ n), lam k := by
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_nbij' (fun k => p * k) (fun v => v / p) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    exact ⟨⟨Nat.mul_pos hp.pos hk.1.1, hk.2⟩, dvd_mul_right p k⟩
  · intro v hv
    simp only [mem_filter, mem_Icc] at hv ⊢
    have h1 : p * (v / p) = v := Nat.mul_div_cancel' hv.2
    have h2 : 0 < v / p := Nat.div_pos (Nat.le_of_dvd hv.1.1 hv.2) hp.pos
    have h3 : v / p ≤ v := Nat.div_le_self v p
    exact ⟨⟨h2, by omega⟩, by omega⟩
  · intro k _
    exact Nat.mul_div_cancel_left k hp.pos
  · intro v hv
    simp only [mem_filter, mem_Icc] at hv
    exact Nat.mul_div_cancel' hv.2
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    rw [lam_mul p k hp (by omega)]

theorem pi_eq (n v : ℕ) (hv : 1 ≤ v) :
    (Nat.primeCounting (n / v) : ℤ)
      = ∑ p ∈ Icc 1 n, if (p.Prime ∧ p * v ≤ n) then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole]
  congr 1
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [mem_filter, mem_range, mem_Icc, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.pos, by nlinarith⟩, h2, h1⟩
  · rintro ⟨_, h2, h1⟩
    exact ⟨h1, h2⟩

theorem om_eq (n v : ℕ) (hv : 1 ≤ v) (hvn : v ≤ n) :
    (v.primeFactors.card : ℤ)
      = ∑ p ∈ Icc 1 n, if (p.Prime ∧ p ∣ v) then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole]
  congr 2
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨⟨h1.pos, le_trans (Nat.le_of_dvd hv h2) hvn⟩, h1, h2⟩
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2, by omega⟩

theorem zero_sum (n : ℕ) :
    ∑ v ∈ Icc 1 n, ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) * lam v = 0 := by
  have h1 : ∀ v ∈ Icc 1 n,
      ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) * lam v
      = ∑ p ∈ Icc 1 n, ((if (p.Prime ∧ p * v ≤ n) then lam v else 0)
          + (if (p.Prime ∧ p ∣ v) then lam v else 0)) := by
    intro v hv
    rw [mem_Icc] at hv
    rw [pi_eq n v hv.1, om_eq n v hv.1 hv.2, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.Prime
  · simp only [hp, true_and]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, key n p hp]
    ring
  · simp [hp]

end OMA.Aux432649

open OMA.Aux432649 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_432649.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hI : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp only [mem_insert, mem_Icc]; omega
  have hz := zero_sum n
  rw [hI, Finset.sum_insert (by simp)] at hz
  have l1 : lam 1 = 1 := by simp [lam]
  rw [l1] at hz
  simp only [Nat.div_one, Nat.primeFactors_one, Finset.card_empty, Nat.cast_zero, add_zero,
    mul_one] at hz
  show _ = -∑ v ∈ Icc 2 n, ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) * lam v
  linarith
