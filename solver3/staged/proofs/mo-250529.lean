import OMAStatements.S_mo_250529
import Mathlib

namespace OMA.S_mo_250529.Proof

open OMA.S_mo_250529

/-- The coefficient sequence of the counterexample: the indicator of `4`. -/
noncomputable def a : ℕ → ℂ := fun n => if n = 4 then 1 else 0

theorem primes22 : primesIn 2 2 = {2} := by
  ext p
  simp only [primesIn, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
    Nat.floor_ofNat]
  constructor
  · rintro ⟨h1, _, h3⟩
    have : 2 ≤ p := by exact_mod_cast h3
    omega
  · rintro rfl
    exact ⟨by norm_num, Nat.prime_two, by norm_num⟩

theorem mem_nats (A B : ℝ) (n : ℕ) : n ∈ natsIn A B ↔ n < ⌊B⌋₊ + 1 ∧ A ≤ (n : ℝ) := by
  simp [natsIn]

theorem lhs : ∑ n ∈ natsIn 4 (2 * 4), a n / (n : ℂ) ^ (0 : ℂ) = 1 := by
  rw [Finset.sum_eq_single 4]
  · simp [a]
  · intro b _ hb
    simp [a, hb]
  · intro h
    exfalso
    apply h
    rw [mem_nats]
    have : ⌊(2 * 4 : ℝ)⌋₊ = 8 := by
      rw [show (2 * 4 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    rw [this]
    norm_num

theorem innerSum : ∑ m ∈ natsIn ((4 : ℝ) / (2 : ℕ)) (2 * 4 / (2 : ℕ)),
    a (2 * m) / ((2 * m : ℕ) : ℂ) ^ (0 : ℂ) *
      (1 / (((({2} : Finset ℕ).filter (fun q => q ∣ m)).card : ℂ) + 1)) = 1 / 2 := by
  rw [Finset.sum_eq_single 2]
  · have : (({2} : Finset ℕ).filter (fun q => q ∣ 2)).card = 1 := by decide
    rw [this]
    simp [a]
    norm_num
  · intro b _ hb
    have : 2 * b ≠ 4 := by omega
    simp [a, this]
  · intro h
    exfalso
    apply h
    rw [mem_nats]
    have : ⌊(2 * 4 / ((2 : ℕ) : ℝ) : ℝ)⌋₊ = 4 := by
      rw [show (2 * 4 / ((2 : ℕ) : ℝ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    rw [this]
    norm_num

theorem last : ∑ n ∈ (natsIn 4 (2 * 4)).filter
    (fun n => Nat.Coprime n (∏ p ∈ ({2} : Finset ℕ), p)), a n / (n : ℂ) ^ (0 : ℂ) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_filter, Finset.prod_singleton] at hn
  have : n ≠ 4 := by
    rintro rfl
    exact absurd hn.2 (by decide)
  simp [a, this]

end OMA.S_mo_250529.Proof

open OMA.S_mo_250529 OMA.S_mo_250529.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250529.main) := by
  intro h
  have h1 := h 4 2 2 a 0 le_rfl le_rfl (by norm_num)
  rw [lhs, primes22, Finset.sum_singleton, last, add_zero] at h1
  have h2 := innerSum
  simp only [Nat.cast_ofNat] at h1 h2
  rw [h2] at h1
  norm_num at h1
