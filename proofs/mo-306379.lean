import OMAStatements.S_mo_306379
import Mathlib

namespace OMA.Aux306379

open OMA.S_mo_306379
open scoped Classical

lemma comp_pos {V E : Type} [Fintype V] [Nonempty V] (u v : E → V) (A : Finset E) :
    1 ≤ components u v A := by
  unfold components
  have : Nonempty (Quot (EdgeRel u v A)) := ⟨Quot.mk _ (Classical.arbitrary V)⟩
  have : Finite (Quot (EdgeRel u v A)) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
  exact Nat.card_pos

lemma comp_mono {V E : Type} [Fintype V] [Fintype E] (u v : E → V) (A : Finset E) :
    components u v Finset.univ ≤ components u v A := by
  unfold components
  have : Finite (Quot (EdgeRel u v A)) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
  apply Nat.card_le_card_of_surjective
    (Quot.map id (fun x y (h : EdgeRel u v A x y) => by
      obtain ⟨e, _, h2⟩ := h
      exact ⟨e, Finset.mem_univ e, h2⟩))
  rintro ⟨x⟩
  exact ⟨Quot.mk _ x, rfl⟩

lemma spans_eq {V E : Type} [Fintype E] (u v : E → V) :
    connectedSpans u v = ∑ A : Finset E, if components u v A = 1 then 1 else 0 := by
  unfold connectedSpans
  rw [Finset.card_filter]

end OMA.Aux306379

open OMA.Aux306379 OMA.S_mo_306379 in
theorem OMA.solution : type_of% @OMA.S_mo_306379.main := by
  intro V E _ _ _ u v C k
  have hC : C = ∑ A : Finset E, if components u v A = 1 then 1 else 0 := spans_eq u v
  constructor
  · rw [Finset.sum_nat_mod]
    have h : ∀ A : Finset E,
        2 ^ components u v A % 4 = if components u v A = 1 then 2 else 0 := by
      intro A
      have h1 := comp_pos u v A
      split_ifs with hc
      · rw [hc]
        norm_num
      · obtain ⟨m, hm⟩ : ∃ m, components u v A = m + 2 := ⟨components u v A - 2, by omega⟩
        rw [hm, pow_add]
        exact Nat.mul_mod_left _ _
    rw [hC, Finset.mul_sum]
    simp only [h, mul_ite, mul_one, mul_zero]
  · by_cases hk : k = 1
    · rw [if_pos hk]
      have hk' : components u v Finset.univ = 1 := hk
      unfold tutte32
      rw [Finset.sum_nat_mod, hC]
      have h : ∀ A : Finset E, 2 ^ (components u v A - components u v Finset.univ) % 2 =
          if components u v A = 1 then 1 else 0 := by
        intro A
        have h1 := comp_pos u v A
        rw [hk']
        split_ifs with hc
        · rw [hc]
          norm_num
        · obtain ⟨m, hm⟩ : ∃ m, components u v A - 1 = m + 1 :=
            ⟨components u v A - 2, by omega⟩
          rw [hm, pow_succ]
          exact Nat.mul_mod_left _ _
      simp only [h]
    · rw [if_neg hk]
      have h0 : C = 0 := by
        rw [hC]
        apply Finset.sum_eq_zero
        intro A _
        have h1 := comp_mono u v A
        have h2 := comp_pos u v (Finset.univ : Finset E)
        have h3 : components u v Finset.univ ≠ 1 := hk
        rw [if_neg (by omega)]
      rw [h0]
