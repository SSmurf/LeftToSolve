import OMAStatements.S_mo_214954
import Mathlib

namespace OMA.Aux214954

open Finset

lemma tot_dvd (G : Type) [Group G] [Fintype G] (d : ℕ) :
    Nat.totient d ∣ #{g : G | orderOf g = d} := by
  classical
  rw [Finset.card_eq_sum_card_image (fun g : G => Subgroup.zpowers g)]
  apply Finset.dvd_sum
  intro H hH
  rw [Finset.mem_image] at hH
  obtain ⟨g0, hg0, rfl⟩ := hH
  rw [Finset.mem_filter] at hg0
  have hord : orderOf g0 = d := hg0.2
  have hcardH : Fintype.card (Subgroup.zpowers g0) = d := by rw [Fintype.card_zpowers, hord]
  have hfib : #{a ∈ ({g : G | orderOf g = d} : Finset G) |
      Subgroup.zpowers a = Subgroup.zpowers g0} = Nat.totient d := by
    rw [← IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers g0) (d := d) (by rw [hcardH])]
    symm
    apply Finset.card_bij (fun (a : Subgroup.zpowers g0) _ => (a : G))
    · intro a ha
      rw [mem_filter] at ha
      have ho : orderOf (a : G) = d := by rw [Subgroup.orderOf_coe]; exact ha.2
      rw [mem_filter, mem_filter]
      refine ⟨⟨mem_univ _, ho⟩, ?_⟩
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a.2)
      rw [Nat.card_zpowers, Nat.card_zpowers, ho, hord]
    · intro a _ b _ h
      exact Subtype.ext h
    · intro g hg
      rw [mem_filter, mem_filter] at hg
      have hmem : g ∈ Subgroup.zpowers g0 := by
        rw [← hg.2]
        exact Subgroup.mem_zpowers g
      refine ⟨⟨g, hmem⟩, ?_, rfl⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← Subgroup.orderOf_coe]
      exact hg.1.2
  rw [hfib]

end OMA.Aux214954

open OMA.Aux214954 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_214954.main := by
  intro G _ _
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hcount : ∀ d : ℕ, Nat.card {g : G // orderOf g = d} = #{g : G | orderOf g = d} := by
    intro d
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun d => #{g : G | orderOf g = d} / Nat.totient d, ?_, ?_⟩
  · intro d _
    rw [hcount]
    exact Nat.div_mul_cancel (tot_dvd G d)
  · have h1 : ∑ d ∈ (Nat.card G).divisors, (#{g : G | orderOf g = d} / Nat.totient d) * Nat.totient d
        = ∑ d ∈ (Nat.card G).divisors, #{g : G | orderOf g = d} :=
      Finset.sum_congr rfl fun d _ => Nat.div_mul_cancel (tot_dvd G d)
    rw [h1, sum_card_orderOf_eq_card_pow_eq_one (Nat.card_pos (α := G)).ne']
    have h2 : ({x : G | x ^ Nat.card G = 1} : Finset G) = Finset.univ := by
      ext x
      simp [pow_card_eq_one']
    rw [h2, Finset.card_univ, Nat.card_eq_fintype_card]
