import OMAStatements.S_mo_235052
import Mathlib

namespace OMA.S_mo_235052.Proof

open OMA.S_mo_235052

theorem chains : (Finset.univ.filter (fun s : Fin 3 → Fin 3 × Fin 3 => IsChain s)) =
    {![(0, 1), (0, 2), (1, 2)], ![(0, 1), (1, 2), (0, 1)], ![(1, 2), (0, 1), (1, 2)],
      ![(1, 2), (0, 2), (0, 1)]} := by
  decide +kernel

theorem alpha_eq (A : Matrix (Fin 3) (Fin 3) ℤ) : alpha 3 A =
    (A 0 0 - A 0 1) * (A 1 0 - A 1 2) * (A 2 1 - A 2 2) +
    (A 0 0 - A 0 1) * (A 1 1 - A 1 2) * (A 2 0 - A 2 1) +
    (A 0 1 - A 0 2) * (A 1 0 - A 1 1) * (A 2 1 - A 2 2) +
    (A 0 1 - A 0 2) * (A 1 0 - A 1 2) * (A 2 0 - A 2 1) := by
  have h : alpha 3 A = ∑ s ∈ Finset.univ.filter (fun s : Fin 3 → Fin 3 × Fin 3 => IsChain s),
      ∏ k, (A k (s k).1 - A k (s k).2) := rfl
  rw [h, chains]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [Fin.prod_univ_three]
  simp
  ring

end OMA.S_mo_235052.Proof

open OMA.S_mo_235052 OMA.S_mo_235052.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_235052.main := by
  intro A
  have hA : ∀ B : Matrix (Fin 3) (Fin 3) ℤ, alpha 3 B = _ := alpha_eq
  constructor
  · intro k l
    rw [hA, hA]
    fin_cases k <;> fin_cases l <;> simp [Equiv.swap_apply_def] <;> ring
  · intro i j hij
    rw [hA, hA]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [Equiv.swap_apply_def]; ring)
