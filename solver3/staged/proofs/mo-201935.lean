import OMAStatements.S_mo_201935
import Mathlib

namespace OMA.S_mo_201935.Proof

lemma c_odd (a b c : ℕ) (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : Nat.Coprime a b) : ¬ 2 ∣ c := by
  intro hc
  have h1 : (a ^ 2 + b ^ 2) % 4 = 0 := by
    rw [h]
    obtain ⟨k, rfl⟩ := hc
    rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
    exact Nat.mul_mod_right 4 _
  have ha : a % 2 = 0 ∧ b % 2 = 0 := by
    have ha4 : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hb4 : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b] at h1
    generalize hra : a % 4 = ra at *
    generalize hrb : b % 4 = rb at *
    interval_cases ra <;> interval_cases rb <;> omega
  have h2 : 2 ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha.1) (Nat.dvd_of_mod_eq_zero ha.2)
  rw [hab.gcd_eq_one] at h2
  omega

lemma sq_eq (a b c : ℕ) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ((a : ZMod (c ^ 2)) + b) ^ 2 = 2 * (a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2)) := by
  have h0 : ((a ^ 2 + b ^ 2 : ℕ) : ZMod (c ^ 2)) = 0 := by
    rw [h]
    exact ZMod.natCast_self _
  push_cast at h0
  linear_combination h0

lemma unit_ab (a b c : ℕ) (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : Nat.Coprime a b) :
    IsUnit ((a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2))) := by
  have h1 : Nat.Coprime a (c ^ 2) := by
    rw [← h, add_comm, pow_two a]
    exact (Nat.coprime_add_mul_right_right a (b ^ 2) a).2 (Nat.Coprime.pow_right 2 hab)
  have h2 : Nat.Coprime b (c ^ 2) := by
    rw [← h, pow_two b]
    exact (Nat.coprime_add_mul_right_right b (a ^ 2) b).2 (Nat.Coprime.pow_right 2 hab.symm)
  have h3 : Nat.Coprime (a * b) (c ^ 2) := Nat.Coprime.mul_left h1 h2
  have := (ZMod.unitOfCoprime (a * b) h3).isUnit
  rwa [ZMod.coe_unitOfCoprime, Nat.cast_mul] at this

lemma unit_two (a b c : ℕ) (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : Nat.Coprime a b) :
    IsUnit (2 : ZMod (c ^ 2)) := by
  have h1 : Nat.Coprime 2 (c ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (c_odd a b c h hab))
  have := (ZMod.unitOfCoprime 2 h1).isUnit
  rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this

end OMA.S_mo_201935.Proof

open OMA.S_mo_201935 OMA.S_mo_201935.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_201935.main := by
  refine ⟨fun a b c h => ⟨(a : ZMod (c ^ 2)) + b, sq_eq a b c h⟩, fun a b c h hab => ?_⟩
  have hsq := sq_eq a b c h
  constructor
  · rintro ⟨x, hx⟩
    have hu : IsUnit x := by
      have := unit_ab a b c h hab
      rw [← hx] at this
      exact (isUnit_pow_iff two_ne_zero).1 this
    obtain ⟨u, rfl⟩ := hu
    refine ⟨((a : ZMod (c ^ 2)) + b) * ((u⁻¹ : (ZMod (c ^ 2))ˣ) : ZMod (c ^ 2)), ?_⟩
    rw [mul_pow, hsq, mul_assoc 2, ← hx, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  · rintro ⟨y, hy⟩
    have hu : IsUnit y := by
      have := unit_two a b c h hab
      rw [← hy] at this
      exact (isUnit_pow_iff two_ne_zero).1 this
    obtain ⟨v, rfl⟩ := hu
    refine ⟨((a : ZMod (c ^ 2)) + b) * ((v⁻¹ : (ZMod (c ^ 2))ˣ) : ZMod (c ^ 2)), ?_⟩
    rw [mul_pow, hsq, ← hy]
    have : ((v : ZMod (c ^ 2)) ^ 2) * ((v⁻¹ : (ZMod (c ^ 2))ˣ) : ZMod (c ^ 2)) ^ 2 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    linear_combination (a : ZMod (c ^ 2)) * b * this
