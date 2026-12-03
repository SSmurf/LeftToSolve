import OMAStatements.S_mo_76030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76030.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have key : ∑ a ∈ Finset.Icc 1 (p - 1), ((p : ℚ) - 1) / (orderOf ((a : ℕ) : ZMod p) : ℚ)
      = ((p : ℚ) - 1) * ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) / (d : ℚ) := by
    have h1 : ∑ a ∈ Finset.Icc 1 (p - 1), ((p : ℚ) - 1) / (orderOf ((a : ℕ) : ZMod p) : ℚ)
        = ∑ u : (ZMod p)ˣ, ((p : ℚ) - 1) / (orderOf u : ℚ) := by
      symm
      refine Finset.sum_bij (fun u _ => (u : ZMod p).val) ?_ ?_ ?_ ?_
      · intro u _
        rw [Finset.mem_Icc]
        have h1 : (u : ZMod p).val < p := ZMod.val_lt _
        have h2 : (u : ZMod p).val ≠ 0 := by
          rw [Ne, ZMod.val_eq_zero]
          exact u.ne_zero
        omega
      · intro u _ v _ h
        exact Units.ext (ZMod.val_injective p h)
      · intro a ha
        rw [Finset.mem_Icc] at ha
        have hpos := hp.pos
        have hne : ((a : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          have := Nat.le_of_dvd (by omega) hd
          omega
        exact ⟨Units.mk0 _ hne, Finset.mem_univ _, ZMod.val_cast_of_lt (by omega)⟩
      · intro u _
        rw [ZMod.natCast_zmod_val, orderOf_units]
    have hmaps : ∀ u ∈ (Finset.univ : Finset (ZMod p)ˣ), orderOf u ∈ (p - 1).divisors := by
      intro u _
      rw [Nat.mem_divisors]
      exact ⟨ZMod.orderOf_units_dvd_card_sub_one u, by have := hp.two_le; omega⟩
    rw [h1, ← Finset.sum_fiberwise_of_maps_to' hmaps (fun d : ℕ => ((p : ℚ) - 1) / (d : ℚ)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' : d ∣ Fintype.card (ZMod p)ˣ := by
      rw [ZMod.card_units]
      exact Nat.dvd_of_mem_divisors hd
    rw [Finset.sum_const, IsCyclic.card_orderOf_eq_totient hd', nsmul_eq_mul]
    ring
  rw [key]
  ring
