import OMAStatements.S_mo_117296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  intro p ℓ hp hℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨n, hn⟩
    have h0 : (∑ i ∈ Finset.range p, (n : ZMod ℓ) ^ i) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).2 hn
      push_cast at this
      exact this
    have hxp : (n : ZMod ℓ) ^ p = 1 := by
      have := geom_sum_mul (n : ZMod ℓ) p
      rw [h0, zero_mul] at this
      exact (sub_eq_zero.1 this.symm)
    by_cases hx1 : (n : ZMod ℓ) = 1
    · left
      rw [hx1] at h0
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
      exact (Nat.prime_dvd_prime_iff_eq hℓ hp).1 ((ZMod.natCast_eq_zero_iff p ℓ).1 h0)
    · right
      have hord : orderOf (n : ZMod ℓ) = p := orderOf_eq_prime hxp hx1
      have hx0 : (n : ZMod ℓ) ≠ 0 := by
        intro h
        rw [h, zero_pow hp.ne_zero] at hxp
        exact zero_ne_one hxp
      have hdvd := ZMod.orderOf_dvd_card_sub_one hx0
      rw [hord] at hdvd
      exact ((Nat.modEq_iff_dvd' hℓ.one_le).2 hdvd).symm
  · rintro (h | h)
    · subst h
      exact ⟨1, by simp⟩
    · have hdvd : p ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ.one_le).1 h.symm
      have hcard : p ∣ Fintype.card (ZMod ℓ)ˣ := by rw [ZMod.card_units]; exact hdvd
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hcard
      have hup : ((u : ZMod ℓ)) ^ p = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
      have hu1 : (u : ZMod ℓ) ≠ 1 := by
        intro h1
        have : u = 1 := Units.ext h1
        rw [this, orderOf_one] at hu
        exact hp.one_lt.ne hu
      have hsum : (∑ i ∈ Finset.range p, (u : ZMod ℓ) ^ i) = 0 := by
        have := geom_sum_mul (u : ZMod ℓ) p
        rw [hup, sub_self] at this
        rcases mul_eq_zero.1 this with h0 | h0
        · exact h0
        · exact absurd (sub_eq_zero.1 h0) hu1
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective (u : ZMod ℓ)
      refine ⟨n, (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).1 ?_⟩
      push_cast
      rw [hn]
      exact hsum
