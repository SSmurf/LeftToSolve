import OMAStatements.S_mo_44410
import Mathlib

namespace OMA.Aux44410
open Polynomial

lemma key (F : Type) [Field F] (n : ℕ) (c : Fin (n + 1) → F) (s : Finset F) (hs : n < s.card)
    (h : ∀ x ∈ s, ∑ m, c m * x ^ (m : ℕ) = 0) : ∀ m, c m = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : F[X], p = ∑ m : Fin (n + 1), C (c m) * X ^ (m : ℕ) := ⟨_, rfl⟩
  have hdeg : p.natDegree < s.card := by
    refine lt_of_le_of_lt ?_ hs
    rw [hp]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ m.isLt)
  have hev : ∀ x ∈ s, p.eval x = 0 := by
    intro x hx
    rw [hp, Polynomial.eval_finsetSum]
    simpa using h x hx
  have hp0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s hev hdeg
  intro m
  have h2 := congrArg (fun q : F[X] => q.coeff (m : ℕ)) hp0
  simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at h2
  rw [Finset.sum_eq_single m] at h2
  · simpa using h2
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Fin.ext h.symm)
  · simp

end OMA.Aux44410

open OMA.Aux44410 in
theorem OMA.solution : type_of% @OMA.S_mo_44410.main := by
  refine ⟨fun F _ n c s hs h => key F n c s hs h, fun F _ hinf n c h => ?_⟩
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq F (n + 1)
  exact key F n c s (by omega) (fun x _ => h x)
