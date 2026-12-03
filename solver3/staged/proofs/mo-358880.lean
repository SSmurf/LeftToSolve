import OMAStatements.S_mo_358880
import Mathlib

namespace OMA.S_mo_358880.Proof

open OMA.S_mo_358880

theorem primeCount_eq (x : ℕ) : primeCount x = Nat.primeCounting x := by
  unfold primeCount
  rw [← Nat.primesLE_card_eq_primeCounting]
  rfl

theorem hit_le (x : ℕ) : hitCount 1 2 0 x ≤ 1 := by
  classical
  unfold hitCount
  have hsub : (Finset.range (x + 1)).filter (HitPrime 1 2 0) ⊆ {2} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hprime, i, -, hdvd⟩ := hp
    have h2 : p ∣ 2 ^ i := by
      have h3 : (p : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by
        simpa using hdvd
      exact Int.natCast_dvd_natCast.1 h3
    have h4 := hprime.dvd_of_dvd_pow h2
    rw [Finset.mem_singleton]
    exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).1 h4
  calc _ ≤ ({2} : Finset ℕ).card := Finset.card_le_card (by convert hsub)
    _ = 1 := Finset.card_singleton 2

end OMA.S_mo_358880.Proof

open OMA.S_mo_358880 OMA.S_mo_358880.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358880.main) := by
  intro h
  obtain ⟨c, hc, hev⟩ := h 1 2 0 le_rfl le_rfl
  have ht := Nat.tendsto_primeCounting
  have hev2 := ht.eventually (Filter.eventually_ge_atTop ⌈2 / c⌉₊)
  obtain ⟨x, hx1, hx2⟩ := (hev.and hev2).exists
  rw [primeCount_eq] at hx1
  have h1 : (hitCount 1 2 0 x : ℝ) ≤ 1 := by exact_mod_cast hit_le x
  have h2 : 2 / c ≤ (Nat.primeCounting x : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hx2)
  rw [div_le_iff₀ hc] at h2
  linarith
