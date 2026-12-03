import OMAStatements.S_mo_84076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84076.main := by
  intro n
  have hset : {x : Fin n → ℝ | ∑ i, (x i ^ 2 - x i) ^ 2 = 0}
      = Set.range (fun (b : Fin n → Bool) (i : Fin n) => if b i then (1 : ℝ) else 0) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_range]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    constructor
    · intro h
      refine ⟨fun i => decide (x i = 1), ?_⟩
      funext i
      have hi := h i (Finset.mem_univ i)
      have h2 : x i * (x i - 1) = 0 := by
        have := pow_eq_zero_iff (two_ne_zero) |>.mp hi
        linear_combination this
      rcases mul_eq_zero.mp h2 with h0 | h1
      · simp [h0]
      · have : x i = 1 := by linarith
        simp [this]
    · rintro ⟨b, rfl⟩ i -
      by_cases hb : b i <;> simp [hb]
  rw [hset, Set.ncard_range_of_injective, Nat.card_eq_fintype_card]
  · simp
  · intro b c hbc
    funext i
    have := congrFun hbc i
    by_cases hb : b i <;> by_cases hc : c i <;> simp_all
