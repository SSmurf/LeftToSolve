import OMAStatements.S_mo_317687
import Mathlib

namespace OMA.S_mo_317687.Proof

open Polynomial

/-- A rational function invariant under `x ↦ x + 2` is constant (polynomial form). -/
theorem const_of_shift (A B : ℚ[X]) (hB : B ≠ 0)
    (h : A.comp (X + 2) * B = A * B.comp (X + 2)) : ∃ c : ℚ, A = C c * B := by
  obtain ⟨u, hu⟩ := B.roots.toFinset.exists_le
  set M : ℕ := ⌈u⌉₊ + 1 with hM
  have hne : ∀ x : ℚ, (M:ℚ) ≤ x → B.eval x ≠ 0 := by
    intro x hx h0
    have hr : x ∈ B.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hB]
      exact h0
    have h1 := hu x hr
    have h2 : u ≤ ⌈u⌉₊ := Nat.le_ceil u
    rw [hM] at hx
    push_cast at hx
    linarith
  set c : ℚ := A.eval (M:ℚ) / B.eval (M:ℚ) with hc
  have hk : ∀ k : ℕ, A.eval ((M:ℚ) + 2 * k) = c * B.eval ((M:ℚ) + 2 * k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [hc, div_mul_cancel₀ _ (hne _ le_rfl)]
    | succ k ih =>
      have h1 := congrArg (eval ((M:ℚ) + 2 * k)) h
      simp only [eval_mul, eval_comp, eval_add, eval_X, eval_ofNat] at h1
      have h2 : (M:ℚ) + 2 * ((k + 1 : ℕ) : ℚ) = (M:ℚ) + 2 * k + 2 := by
        push_cast
        ring
      rw [h2]
      have hb := hne ((M:ℚ) + 2 * k) (by
        have : (0:ℚ) ≤ k := Nat.cast_nonneg k
        linarith)
      rw [ih] at h1
      have h3 : (A.eval ((M:ℚ) + 2 * k + 2) - c * B.eval ((M:ℚ) + 2 * k + 2)) *
          B.eval ((M:ℚ) + 2 * k) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact absurd h4 hb
  refine ⟨c, ?_⟩
  have hz : A - C c * B = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (M:ℚ) + 2 * k)
    · intro a b hab
      simpa using hab
    · intro k
      simp [IsRoot, hk k]
  exact sub_eq_zero.1 hz

theorem mem_bot_of (f : RatFunc ℚ) (r s r' s' : ℚ[X])
    (h1 : f = algebraMap ℚ[X] (RatFunc ℚ) (r.comp (X ^ 2)) /
      algebraMap ℚ[X] (RatFunc ℚ) (s.comp (X ^ 2)))
    (h2 : f = algebraMap ℚ[X] (RatFunc ℚ) (r'.comp ((X - 1) ^ 2)) /
      algebraMap ℚ[X] (RatFunc ℚ) (s'.comp ((X - 1) ^ 2))) :
    ∃ c : ℚ, f = algebraMap ℚ[X] (RatFunc ℚ) (C c) := by
  have hinj : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) :=
    IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hA : (r.comp (X ^ 2)).comp (-X) = r.comp (X ^ 2) := by
    rw [comp_assoc]
    simp
  have hB' : (s.comp (X ^ 2)).comp (-X) = s.comp (X ^ 2) := by
    rw [comp_assoc]
    simp
  have hsq : ((X - 1 : ℚ[X]) ^ 2).comp (X + 2) = ((X - 1 : ℚ[X]) ^ 2).comp (-X) := by
    simp
    ring
  have hC2 : (r'.comp ((X - 1) ^ 2)).comp (X + 2) = (r'.comp ((X - 1) ^ 2)).comp (-X) := by
    rw [comp_assoc, comp_assoc, hsq]
  have hD2 : (s'.comp ((X - 1) ^ 2)).comp (X + 2) = (s'.comp ((X - 1) ^ 2)).comp (-X) := by
    rw [comp_assoc, comp_assoc, hsq]
  have hneg : ∀ p : ℚ[X], p ≠ 0 → p.comp (-X) ≠ 0 := by
    intro p hp h
    apply hp
    have h3 := congrArg (fun q : ℚ[X] => q.comp (-X)) h
    simp only [comp_assoc] at h3
    simpa using h3
  generalize r.comp (X ^ 2) = A at *
  generalize s.comp (X ^ 2) = B at *
  generalize r'.comp ((X - 1) ^ 2) = Cc at *
  generalize s'.comp ((X - 1) ^ 2) = D at *
  by_cases hB : B = 0
  · exact ⟨0, by rw [h1, hB]; simp⟩
  by_cases hD : D = 0
  · exact ⟨0, by rw [h2, hD]; simp⟩
  by_cases hC : Cc = 0
  · exact ⟨0, by rw [h2, hC]; simp⟩
  have hφB : algebraMap ℚ[X] (RatFunc ℚ) B ≠ 0 := fun h => hB (hinj (by rw [h, map_zero]))
  have hφD : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 := fun h => hD (hinj (by rw [h, map_zero]))
  have hAD : A * D = Cc * B := by
    apply hinj
    rw [map_mul, map_mul]
    have h3 := h1.symm.trans h2
    rw [div_eq_div_iff hφB hφD] at h3
    exact h3
  have e1 : A.comp (X + 2) * D.comp (-X) = Cc.comp (-X) * B.comp (X + 2) := by
    have h3 := congrArg (fun p : ℚ[X] => p.comp (X + 2)) hAD
    simp only [mul_comp] at h3
    rw [hC2, hD2] at h3
    exact h3
  have e2 : A * D.comp (-X) = Cc.comp (-X) * B := by
    have h3 := congrArg (fun p : ℚ[X] => p.comp (-X)) hAD
    simp only [mul_comp] at h3
    rw [hA, hB'] at h3
    exact h3
  have key : A.comp (X + 2) * B = A * B.comp (X + 2) := by
    have h3 : (A.comp (X + 2) * B - A * B.comp (X + 2)) * (Cc.comp (-X) * D.comp (-X)) = 0 := by
      linear_combination (Cc.comp (-X) * B) * e1 - (Cc.comp (-X) * B.comp (X + 2)) * e2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · exact absurd h4 (mul_ne_zero (hneg Cc hC) (hneg D hD))
  obtain ⟨c, hc⟩ := const_of_shift A B hB key
  refine ⟨c, ?_⟩
  rw [h1, hc, map_mul, mul_div_cancel_right₀ _ hφB]

end OMA.S_mo_317687.Proof

open Polynomial OMA.S_mo_317687.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_317687.main := by
  rw [eq_bot_iff]
  intro f hf
  rw [IntermediateField.mem_inf] at hf
  obtain ⟨hf1, hf2⟩ := hf
  rw [IntermediateField.mem_adjoin_simple_iff] at hf1 hf2
  obtain ⟨r, s, h1⟩ := hf1
  obtain ⟨r', s', h2⟩ := hf2
  have conv : ∀ (p q : ℚ[X]), Polynomial.aeval (algebraMap ℚ[X] (RatFunc ℚ) q) p =
      algebraMap ℚ[X] (RatFunc ℚ) (p.comp q) := by
    intro p q
    unfold Polynomial.comp
    rw [Polynomial.hom_eval₂, Polynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  have hX2 : (RatFunc.X : RatFunc ℚ) ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2) := by
    rw [map_pow, RatFunc.algebraMap_X]
  have hX1 : ((RatFunc.X : RatFunc ℚ) - 1) ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) ((X - 1) ^ 2) := by
    rw [map_pow, map_sub, RatFunc.algebraMap_X, map_one]
  rw [hX2, conv, conv] at h1
  rw [hX1, conv, conv] at h2
  obtain ⟨c, hc⟩ := mem_bot_of f r s r' s' h1 h2
  rw [hc]
  have hcc : algebraMap ℚ[X] (RatFunc ℚ) (C c) = algebraMap ℚ (RatFunc ℚ) c := by
    have h3 : (algebraMap ℚ[X] (RatFunc ℚ)).comp C = algebraMap ℚ (RatFunc ℚ) :=
      Subsingleton.elim _ _
    rw [← h3]
    rfl
  rw [hcc]
  exact IntermediateField.algebraMap_mem _ c
