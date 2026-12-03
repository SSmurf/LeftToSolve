import OMAStatements.S_mo_475667
import Mathlib

namespace OMA.S_mo_475667.Proof

lemma key (m k : ℕ) :
    ∑ j ∈ Finset.range (m+1), ((m.choose j : ℤ) * ((-1 : ℤ)^(j - k) * (j.choose k : ℤ)))
      = if m = k then 1 else 0 := by
  rcases lt_or_ge m k with h | h
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero
    intro j hj
    have : j < k := by have := Finset.mem_range.1 hj; omega
    rw [Nat.choose_eq_zero_of_lt this]; simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show k + d + 1 = k + (d + 1) by ring, Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range k,
        (((k + d).choose x : ℤ) * ((-1 : ℤ) ^ (x - k) * (x.choose k : ℤ))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj)]; simp
    have h2 : ∀ i ∈ Finset.range (d+1),
        (((k + d).choose (k + i) : ℤ) * ((-1 : ℤ) ^ (k + i - k) * ((k + i).choose k : ℤ)))
          = ((k+d).choose k : ℤ) * ((-1 : ℤ)^i * (d.choose i : ℤ)) := by
      intro i hi
      have hi' : i ≤ d := by have := Finset.mem_range.1 hi; omega
      have := Nat.choose_mul (n := k + d) (k := k + i) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
      rw [Nat.add_sub_cancel_left]
      have hz : (((k + d).choose (k + i) : ℤ) * ((k + i).choose k : ℤ))
          = ((k+d).choose k : ℤ) * (d.choose i : ℤ) := by exact_mod_cast this
      linear_combination (-1 : ℤ)^i * hz
    rw [h1, zero_add, Finset.sum_congr rfl h2, ← Finset.mul_sum,
      Int.alternating_sum_range_choose]
    by_cases hd : d = 0
    · subst hd; simp
    · rw [if_neg hd, if_neg (by omega)]; simp

end OMA.S_mo_475667.Proof

open OMA.S_mo_475667.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_475667.main := by
  intro n α _ A k _
  classical
  set U := Finset.univ.biUnion A with hU
  calc ((U.filter (fun x => (Finset.univ.filter (fun i => x ∈ A i)).card = k)).card : ℤ)
      = ∑ x ∈ U, (if (Finset.univ.filter (fun i => x ∈ A i)).card = k then (1:ℤ) else 0) := by
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ x ∈ U, ∑ J ∈ (Finset.univ.filter (fun i => x ∈ A i)).powerset,
          ((-1:ℤ)^(J.card - k) * (J.card.choose k : ℤ)) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_powerset_apply_card (f := fun j => (-1:ℤ)^(j - k) * (j.choose k : ℤ)),
          ← key]
        exact Finset.sum_congr rfl (fun j _ => by rw [nsmul_eq_mul])
    _ = ∑ x ∈ U, ∑ J : Finset (Fin n), (if ∀ j ∈ J, x ∈ A j then
          ((-1:ℤ)^(J.card - k) * (J.card.choose k : ℤ)) else 0) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext J; simp [Finset.subset_iff]
    _ = ∑ J : Finset (Fin n), ∑ x ∈ U, (if ∀ j ∈ J, x ∈ A j then
          ((-1:ℤ)^(J.card - k) * (J.card.choose k : ℤ)) else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun J _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
