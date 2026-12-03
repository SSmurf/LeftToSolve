import OMAStatements.S_mo_369751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369751.main := by
  intro n U V hU hV
  have hpU : ∀ p ∈ U, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hU hp)
  have hpV : ∀ p ∈ V, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hV hp)
  have hUprod : ∏ p ∈ U, p = (∏ p ∈ U \ V, p) * ∏ p ∈ U ∩ V, p := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter U V), Finset.sdiff_union_inter]
  have hVprod : ∏ p ∈ V, p = (∏ p ∈ V \ U, p) * ∏ p ∈ U ∩ V, p := by
    rw [Finset.inter_comm U V, ← Finset.prod_union (Finset.disjoint_sdiff_inter V U),
      Finset.sdiff_union_inter]
  have hsymm : ∏ p ∈ symmDiff U V, p = (∏ p ∈ U \ V, p) * ∏ p ∈ V \ U, p := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.prod_union disjoint_sdiff_sdiff]
  have hcop : Nat.Coprime (∏ p ∈ U \ V, p) (∏ p ∈ V \ U, p) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    rw [Finset.mem_sdiff] at hp hq
    refine (Nat.coprime_primes (hpU p hp.1) (hpV q hq.1)).mpr ?_
    rintro rfl
    exact hp.2 hq.1
  have hCpos : 0 < ∏ p ∈ U ∩ V, p :=
    Finset.prod_pos fun p hp => (hpU p (Finset.mem_inter.mp hp).1).pos
  have hgcd : Nat.gcd ((∏ p ∈ U \ V, p) * ∏ p ∈ U ∩ V, p) ((∏ p ∈ V \ U, p) * ∏ p ∈ U ∩ V, p)
      = ∏ p ∈ U ∩ V, p := by
    rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  rw [hsymm, hUprod, hVprod, hgcd]
  refine ⟨?_, rfl⟩
  symm
  apply Nat.div_eq_of_eq_mul_left (pow_pos hCpos 2)
  ring
