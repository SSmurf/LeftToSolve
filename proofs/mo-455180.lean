import OMAStatements.S_mo_455180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455180.main := by
  intro p _
  constructor
  · rintro ⟨q, hq, hT⟩
    have hinj : Function.Injective q := Finite.injective_iff_surjective.2 hq
    obtain ⟨t1, h1⟩ := hq 1
    obtain ⟨t2, h2⟩ := hq (-1)
    have e : q (2 * t1) = q (2 * t2) := by rw [← hT, ← hT, h1, h2]; ring
    have e2 := hinj e
    by_contra hp
    have h2u : (2 : ZMod p) ≠ 0 := by
      intro h0
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
    have ht : t1 = t2 := mul_left_cancel₀ h2u e2
    rw [ht, h2] at h1
    apply h2u
    linear_combination (-1 : ZMod p) * h1
  · rintro rfl
    have h2 : (2 : ZMod 2) = 0 := rfl
    refine ⟨fun t => t + 1, fun y => ⟨y - 1, by ring⟩, fun t => ?_⟩
    show 2 * (t + 1) ^ 2 - 1 = 2 * t + 1
    linear_combination ((t + 1) ^ 2 - t - 1) * h2
