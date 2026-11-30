import OMAStatements.S_mo_25955
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_25955.main := by
  intro n m a b h hab
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => (x i : ℚ), fun j => by rw [← hx j]; push_cast; rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun i => ⌊∑ k ∈ Finset.range (i+1), x k⌋ - ⌊∑ k ∈ Finset.range i, x k⌋, fun j => ?_⟩
    have hle : (a j).val ≤ (b j).val + 1 := Nat.le_succ_of_le (hab j)
    have hx' := hx j
    rw [Finset.sum_Ico_eq_sub _ hle] at hx' ⊢
    rw [Finset.sum_range_sub (fun i => ⌊∑ k ∈ Finset.range i, x k⌋),
      Finset.sum_range_sub (fun i => ⌊∑ k ∈ Finset.range i, x k⌋)]
    have e : ∑ k ∈ Finset.range ((b j).val + 1), x k
        = ∑ k ∈ Finset.range (a j).val, x k + (h j : ℚ) := by linarith
    rw [e, Int.floor_add_intCast]
    ring
