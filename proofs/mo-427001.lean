import OMAStatements.S_mo_427001
import Mathlib

open OMA.S_mo_427001 in
theorem OMA.solution : type_of% @OMA.S_mo_427001.main := by
  intro r
  have hqp : (Nat.nth Nat.Prime r).Prime := Nat.prime_nth_prime r
  have hcount : Nat.count Nat.Prime (Nat.nth Nat.Prime r) = r :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r
  generalize Nat.nth Nat.Prime r = q at hqp hcount
  constructor
  · refine ⟨Set.Ico (0:ℤ) q, ⟨(Finset.range q).filter Nat.Prime, ?_, ?_, ?_⟩, ?_⟩
    · rw [← Nat.count_eq_card_filter_range, hcount]
    · intro p hp; exact (Finset.mem_filter.1 hp).2
    · intro a ha b hb hab p hp hdvd
      rw [Set.mem_Ico] at ha hb
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hp⟩
      have h1 : (p:ℤ) ∣ |b - a| := (dvd_abs _ _).2 hdvd
      have h2 : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hab))
      have h3 := Int.le_of_dvd h2 h1
      have h4 : |b - a| < q := by rw [abs_lt]; constructor <;> omega
      exact_mod_cast lt_of_le_of_lt h3 h4
    · rw [← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard, Int.card_Ico]
      simp
  · rintro k ⟨S, ⟨P, hPc, -, hS⟩, rfl⟩
    have hQ : ((Finset.range (q+1)).filter Nat.Prime).card = r + 1 := by
      rw [← Nat.count_eq_card_filter_range, Nat.count_succ, hcount, if_pos hqp]
    obtain ⟨p0, hp0Q, hp0P⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [hPc, hQ]; omega : P.card < ((Finset.range (q+1)).filter Nat.Prime).card)
    rw [Finset.mem_filter, Finset.mem_range] at hp0Q
    obtain ⟨hp0q, hp0⟩ := hp0Q
    have : Fact p0.Prime := ⟨hp0⟩
    have hinj : Set.InjOn (fun a : ℤ => (a : ZMod p0)) S := by
      intro a ha b hb hab
      by_contra hne
      exact hp0P (hS a ha b hb hne p0 hp0
        ((ZMod.intCast_eq_intCast_iff_dvd_sub a b p0).1 hab))
    calc S.encard = ((fun a : ℤ => (a : ZMod p0)) '' S).encard := hinj.encard_image.symm
      _ ≤ (Set.univ : Set (ZMod p0)).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = (p0 : ENat) := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]
      _ ≤ q := by exact_mod_cast Nat.lt_succ_iff.1 hp0q
